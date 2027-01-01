import Fox.Flow.Numeric.Soundness

/- Partition each unlinked role by its numeric guard boundaries. Within a
   cell the only remaining numeric question can be whether the incoming
   value equals the saved value. Keep both answers when both are possible. -/
namespace Fox.Flow.Numeric
open Host

structure Interval where
  lo : Nat := 0
  hi : Nat := 0
  deriving BEq, Inhabited

structure Shape where
  tag : String
  fields : Table Domain
  deriving BEq, Inhabited

def Shape.scalar (s : Shape) := s.fields.any fun (_,d) => d != .key

def Shape.values (s : Shape) (k : Int) (n : Nat) : Values :=
  s.fields.map fun (name,d) => (name,.num (if d == .key then k else n))

def Shape.number (s : Shape) (r : Record) :=
  ((s.fields.zip r.fields).findSome? fun ((_,d),(_,x)) =>
    if d == .key then none else some (x.val []).toNat).getD 0

private def unsupported {α} (why : String) : Check α :=
  .error ("inconclusive: numeric flow partition requires " ++ why)

private def shape (p : Program) (schema : Schema) (tag : String) : Check Shape := do
  let some fields := schema.lookup tag | throw s!"unknown numeric flow stage or event {tag}"
  let fs := fields.map fun (f,t) => (f,(p.types.lookup t).get!)
  if fs.any (·.2 == .instant) || fs.countP (·.2 == .key) > 1 || fs.countP (·.2 != .key) > 1 then
    unsupported s!"at most one key and one bounded number in {tag}"
  return ⟨tag,fs⟩

private def literal : Expr → Bool
  | .var _ | .num _ => true
  | _ => false

private def boundaries : Expr → Check (List Nat)
  | .truth _ => .ok []
  | .op op a b => do
    if op matches .both | .either | .neg then
      return (← boundaries a) ++ (← boundaries b)
    let .cmp rel := op | unsupported "comparisons without arithmetic"
    unless literal a && literal b do unsupported "comparisons without arithmetic"
    match a,b with
    | .var _,.var _ =>
      if rel.requiresOrder then unsupported "equality tests between fields"
      return []
    | .num n,_ | _,.num n => return [n.toNat,n.toNat+1]
    | _,_ => unsupported "literal comparisons"
  | _ => unsupported "boolean combinations of comparisons"

private def intervals (cuts : List Nat) (s : Shape) : List Interval :=
  match s.fields.find? (·.2 != .key) with
  | some (_,.number lo hi) =>
    let starts := lo :: cuts.filter (fun n => lo < n && n ≤ hi)
    starts.zipWith (fun a b => ⟨a,b-1⟩) (starts.drop 1 ++ [hi+1])
  | _ => [{}]

-- Only the numeric value is abstract. Keep the canonical key and age
-- for every alias, including changes to peers caused by time and by the
-- host renaming all live keys after a commit.
structure Component where
  name : String
  shape : Shape
  range : Interval
  key : Int
  age : Nat
  deriving BEq, Inhabited

structure Node where
  parts : Array Component
  sample : Population
  path : String
  deriving Inhabited

structure Input where
  role : Nat
  shape : Shape
  key : Int
  delay : Nat
  deriving Inhabited

inductive Test where
  | any | same | different
  deriving Inhabited, BEq

inductive Projection where
  | saved | incoming | literal (n : Nat)
  deriving Inhabited

structure Cell where
  range : Interval
  test : Test
  selected : Nat
  dest : Option Nat
  value : Projection
  deriving Inhabited

structure RowData where
  groups : List (Input × List Cell)
  edges : List Nat
  deriving Inhabited

structure Plan where
  nodes : Array Node
  rows : Array RowData
  deriving Inhabited

-- A saved price and a new price only need separate equality cases
-- when a guard can observe both numbers.
private def compares (r : Route) (state event : Shape) : Bool := Id.run do
  let some (x,_) := state.fields.find? (·.2 != .key) | return false
  let some (y,_) := event.fields.find? (·.2 != .key) | return false
  return r.rules.any fun b =>
    let names := b.enabled.names
    names.contains ("state_" ++ x) && names.contains ("event_" ++ y)

private def tests (compare : Bool) (a b : Interval) : List Test :=
  if !compare || a != b || a.lo == a.hi then [.any] else [.same,.different]

private def events (m : Model) (n : Node) : Check (List Input) := do
  let c := n.sample[0]!
  let expiry := fun name delay => Input.mk (n.parts.findIdx (·.name == name)) ⟨"after",[]⟩ 0 delay
  if let some name := firstDue m c then return [expiry name 0]
  let mut out := #[]
  for d in Clock.offsets (clockPlan m c) (deadlines m c) do
    if let some name := firstDue m (advance m c d) then
      out := out.push (expiry name d)
    else
      for ep in ports m c do
        let i := n.parts.findIdx (·.name == ep.1)
        let p := m.roles[i]!.2.program
        let s ← shape p p.events ep.2
        let ks := if s.fields.any (·.2 == .key) then
          Payload.choices (Payload.options [] (liveKeys c) []) .key else [0]
        for k in ks do out := out.push ⟨i,s,k,d⟩
  return out.toList

-- The next number must be a projection or a literal. Work is still
-- evaluated by the real batch, and cannot feed back through a link.
private def projection (s : Shape) (r : Record) : Check Projection := do
  let some (f,_) := s.fields.find? (·.2 != .key) | return .literal 0
  match r.fields.lookup f with
  | some (.var v) =>
    if v.startsWith "state_" then return .saved
    if v.startsWith "event_" then return .incoming
    unsupported "a saved or incoming number"
  | some (.num i) => return .literal i.toNat
  | _ => unsupported "a copied or constant number in the next state"

private def boundariesFor (m : Model) (name : String) (role : Role) : Check (List Nat) := do
  let p := role.program
  let mut cuts := []
  for r in p.routes do
    if r.event != "after" && !m.accepts.contains (name,r.event) then continue
    for b in r.rules do
      cuts := (← boundaries b.enabled) ++ cuts
      if let .commit t _ := b.result then
        for (_,v) in t.fields do
          unless literal v do unsupported "copied or constant state fields"
  for (_,d) in p.types do
    if let .number lo hi := d then cuts := lo :: (hi+1) :: cuts
  cuts := cuts.eraseDups.mergeSort
  if cuts.length > 128 then unsupported s!"at most 128 numeric boundaries in {name}"
  return cuts

private def components (m : Model) (cuts : Array (List Nat)) (c : Case) :
    Check (Array Component) := do
  let mut parts := #[]
  for (name,t) in c, i in [:c.length] do
    let p := m.roles[i]!.2.program
    let s ← if t.state.tag == "fresh" then pure (Shape.mk "fresh" [])
      else shape p p.states t.state.tag
    let x := s.number t.state
    let key := ((s.fields.zip t.state.fields).findSome? fun ((_,d),(_,v)) =>
      if d == .key then some (v.val []) else none).getD 0
    unless t.state.fields == s.values key x && t.stack.isEmpty && t.credits.isEmpty do
      unsupported s!"plain records in {name}"
    let some box := (intervals cuts[i]! s).find? fun b => b.lo ≤ x && x ≤ b.hi
      | unsupported s!"an in-range result in {name}"
    parts := parts.push ⟨name,s,box,key,t.age⟩
  return parts

-- A key and age are exact. The position in the array identifies the
-- alias even when a program is used under several names.
def Node.contains (n : Node) (pop : Population) : Bool :=
  pop.size == 1 && pop[0]!.length == n.parts.size &&
    (n.parts.toList.zip pop[0]!).all fun (part,name,t) =>
      let x := part.shape.number t.state
      name == part.name && t.state.tag == part.shape.tag && t.age == part.age &&
        part.range.lo ≤ x && x ≤ part.range.hi && t.state.fields == part.shape.values part.key x &&
        t.stack.isEmpty && t.credits.isEmpty

def discover (m : Model) : Check Plan := do
  unless m.links.isEmpty && m.edits.isEmpty && m.offers.isEmpty && m.roles.all (·.2.journal.isNone) do
    unsupported "only accepted ports without links, journals or edits"
  if Zone.dense m then unsupported "a finite clock plan without clock zones"
  let cuts := (← m.roles.mapM fun (name,r) => boundariesFor m name r).toArray
  let start := initial m 1
  let mut nodes : Array Node := #[⟨← components m cuts start[0]!,start,"fresh"⟩]
  let mut rows : Array RowData := #[]
  let mut count := 0
  while rows.size < nodes.size do
    let n := nodes[rows.size]!
    let c := n.sample[0]!
    let mut groups := #[]
    let mut edges := []
    for input in ← events m n do
      let part := n.parts[input.role]!
      let name := part.name
      let p := m.roles[input.role]!.2.program
      let s := c[input.role]!.2.state
      let x := part.shape.number s
      let r ← p.route s.tag input.shape.tag
      let compare := compares r part.shape input.shape
      let mut cells := #[]
      for range in intervals cuts[input.role]! input.shape do
        for test in tests compare part.range range do
          count := count + 1
          if count > 100000 then throw "inconclusive: numeric flow exceeds 100000 attempts"
          let y := match test with
            | .any => range.lo
            | .same => x
            | .different => if x == range.lo then range.hi else range.lo
          let e : Record := ⟨input.shape.tag,input.shape.values input.key y⟩
          let a : Attempt := ⟨0,advance m c input.delay,(name,e)⟩
          let d := if input.delay == 0 then "" else s!"+{input.delay} ms "
          let label := s!"[1] {d}{name}.{concreteRecord e}"
          let path := s!"{n.path} -> {label}"
          let result ← (run m n.sample a).mapError fun msg => s!"{msg}\n  {path}"
          let env := s.assignment "state" ++ e.assignment "event"
          let some selected := r.rules.findIdx? (·.enabled.holds env) | throw "missing decision"
          let mut dest := none
          let mut value := Projection.literal 0
          if let some pop := result then
            let parts ← components m cuts pop[0]!
            let .commit raw _ := r.rules[selected]!.result | throw "missing commit"
            value ← projection parts[input.role]!.shape raw
            let j := nodes.findIdx (·.parts == parts)
            if j == nodes.size then
              if j ≥ 2000 then throw "inconclusive: numeric flow exceeds 2000 configurations"
              nodes := nodes.push ⟨parts,pop,path⟩
            dest := some j
            unless edges.contains j do edges := j :: edges
          cells := cells.push (Cell.mk range test selected dest value)
      groups := groups.push (input,cells.toList)
    rows := rows.push (RowData.mk groups.toList edges)
  return ⟨nodes,rows⟩

end Fox.Flow.Numeric
