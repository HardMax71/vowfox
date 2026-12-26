import Fox.Flow.Numeric.Soundness

/- Partition an unlinked role by every numeric guard boundary. Within a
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
  deriving Inhabited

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
    if op == "and" || op == "or" || op == "not" then
      return (← boundaries a) ++ (← boundaries b)
    unless literal a && literal b && ["==","!=","<",">","<=",">="].contains op do
      unsupported "comparisons without arithmetic"
    match a,b with
    | .var _,.var _ =>
      unless op == "==" || op == "!=" do unsupported "equality tests between fields"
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

structure Node where
  shape : Shape
  range : Interval
  sample : Population
  path : String
  deriving Inhabited

structure Input where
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
  selected : Option Nat
  dest : Option Nat
  value : Projection
  deriving Inhabited

structure RowData where
  groups : List (Input × List Cell)
  edges : List Nat
  deriving Inhabited

structure Plan where
  name : String
  nodes : Array Node
  rows : Array RowData
  deriving Inhabited

private def tests (a b : Interval) : List Test :=
  if a != b then [.any]
  else if a.lo == a.hi then [.same]
  else [.same,.different]

private def events (m : Model) (p : Program) (n : Node) : Check (List Input) := do
  let c := n.sample[0]!
  let mut out := #[]
  for d in Clock.offsets (clockPlan m c) (deadlines m c) do
    if (firstDue m (advance m c d)).isSome then
      out := out.push ⟨⟨"after",[]⟩,0,d⟩
    else
      for ep in m.accepts do
        let s ← shape p p.events ep.2
        let ks := if s.fields.any (·.2 == .key) then
          Payload.choices (Payload.options [] (liveKeys c) []) .key else [0]
        for k in ks do out := out.push ⟨s,k,d⟩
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

def discover (m : Model) : Check Plan := do
  let [(name,role)] := m.roles | unsupported "a single participant"
  unless m.links.isEmpty && m.edits.isEmpty && m.offers.isEmpty && role.journal.isNone do
    unsupported "only accepted ports without links, journals or edits"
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
  if cuts.length > 128 then unsupported "at most 128 numeric boundaries"
  let mut nodes : Array Node := #[⟨⟨"fresh",[]⟩,{},initial m 1,"fresh"⟩]
  let mut rows : Array RowData := #[]
  let mut count := 0
  while rows.size < nodes.size do
    let n := nodes[rows.size]!
    let c := n.sample[0]!
    let s := c.head!.2.state
    let x := n.shape.number s
    let mut groups := #[]
    let mut edges := []
    for input in ← events m p n do
      let mut cells := #[]
      for range in intervals cuts input.shape do
        for test in tests n.range range do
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
          let mut selected := none
          let mut dest := none
          let mut value := Projection.literal 0
          if !closedPort m c (name,e.tag) then
            let r ← p.route s.tag e.tag
            let env := s.assignment "state" ++ e.assignment "event"
            selected := r.rules.findIdx? (·.enabled.holds env)
            if let some pop := result then
              let t := pop[0]!.head!.2
              let target ← shape p p.states t.state.tag
              let v := target.number t.state
              unless t.age == 0 && t.state.fields == target.values (-1) v do
                unsupported "a canonical key and a reset clock"
              let some box := (intervals cuts target).find? fun b => b.lo ≤ v && v ≤ b.hi
                | unsupported "an in-range result"
              let some idx := selected | throw "missing decision"
              let .commit raw _ := r.rules[idx]!.result | throw "missing commit"
              value ← projection target raw
              let j := nodes.findIdx fun node => node.shape.tag == target.tag && node.range == box
              if j == nodes.size then
                if j ≥ 2000 then throw "inconclusive: numeric flow exceeds 2000 configurations"
                nodes := nodes.push ⟨target,box,pop,path⟩
              dest := some j
              unless edges.contains j do edges := j :: edges
          cells := cells.push (Cell.mk range test selected dest value)
      groups := groups.push (input,cells.toList)
    rows := rows.push ⟨groups.toList,edges⟩
  return ⟨name,nodes,rows⟩

end Fox.Flow.Numeric
