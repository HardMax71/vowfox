import Fox.Decision.Language

/- Bounded sets are state abbreviations. Only the occupied prefix matters.
   The expansion is shared by source replay and independent code recovery.
   A range obligation catches overflow and an invariant catches duplicates. -/
namespace Fox.Sets

private structure Shape where
  name : String
  ty : String
  key : String
  cap : Nat
  deriving Inhabited

private def Shape.count (s : Shape) := s.name ++ "Count"
private def Shape.slot (s : Shape) (i : Nat) := s.name ++ "Key" ++ toString (i+1)
private def Shape.indices (s : Shape) := List.range s.cap

private def leaf (l : Nat) (k : String) : Node := .mk k l #[]
private def num (l i : Nat) : Node := .mk "atom" l #[leaf l (toString i)]
private def ref (l : Nat) (owner f : String) : Node :=
  .mk "atom" l #[leaf l owner,leaf l ".",leaf l f]
private def bin (a : Node) (op : String) (b : Node) : Node :=
  .mk "expr" a.line #[a,leaf a.line op,b]
private def choose (test x y : Node) : Node :=
  let t := leaf test.line
  .mk "atom" test.line #[t "(",t "if",test,t "then",x,t "else",y,t ")"]

private def unbox (n : Node) : Node := Id.run do
  let mut a := n
  for _ in [:n.depth] do
    if a.parts.size != 1 || a.kind == "atom" then break
    a := a.arg 0
  return a

private def member (s : Shape) (owner : String) (x : Node) (limit : Nat) : Node :=
  let field := ref x.line owner
  let tests := (List.range limit).map fun i =>
    bin (bin (field s.count) ">" (num x.line i)) "and" (bin (field (s.slot i)) "==" x)
  tests.drop 1 |>.foldl (bin · "or" ·) tests.head!

private def projection (shapes : List Shape) (n : Node) : Check (String × Shape) := do
  let a := unbox n
  ensure a (a.kind == "atom" && a.parts.size == 3 && a.word 1 == "." &&
      ["state","next"].contains (a.word 0)) "expected state or next set field"
  let some s := shapes.find? (·.name == a.word 2) | throw s!"line {n.line}: unknown set {a.text}"
  return (a.word 0,s)

private def update (shapes : List Shape) (s : Shape) (a : Node) : Check (List Node) := do
  ensure a (a.parts.size == 3) "set update needs an explicit value"
  let l := a.line
  let t := leaf l
  let arg := fun f v => Node.mk "argument" l #[t f,t "=", .mk "expr" l #[v]]
  let n := unbox (a.arg 2)
  let args := n.all "expr"
  let op := n.word 0
  if op == "empty" || op == "members" then
    ensure a (!args.isEmpty && args.length <= s.cap && (op != "empty" || args.length == 1))
      "empty needs one key as padding, members needs one to capacity keys"
    let count := if op == "empty" then 0 else args.length
    return arg s.count (num l count) :: s.indices.map fun i =>
      arg (s.slot i) (args[i]?.getD args.head!)
  let copy := op == "state"
  ensure a (copy || (["insert","remove"].contains op && args.length == 2))
    "expected empty, members, insert, remove or a state set"
  let (owner,src) ← projection shapes (if copy then n else args.head!)
  ensure a (owner == "state" && src.ty == s.ty) "set update needs the same state set type"
  let f := ref l owner
  let count := f src.count
  let slot := fun i => f (src.slot i)
  if copy then return arg s.count count :: s.indices.map fun i => arg (s.slot i) (slot i)
  let key := args[1]!
  let found := member src owner key s.cap
  let add := op == "insert"
  let next := if add then choose found count (bin count "+" (num l 1))
    else choose found (bin count "-" (num l 1)) count
  return arg s.count next :: s.indices.map fun i =>
    -- A repeated insertion must preserve even the unused slots. Otherwise
    -- an exact record contract could distinguish the retry from a no-op.
    let free := bin count "==" (num l i)
    let fresh := if i == 0 then free else
      bin free "and" (.mk "negation" l #[t "not",member src owner key i])
    let value := if add then choose fresh key (slot i)
      else if i+1 == s.cap then slot i
      else choose (member src owner key (i+1)) (slot (i+1)) (slot i)
    arg (s.slot i) value

private def rewrite (shapes : List Shape) (n : Node) : Check Node := do
  if n.parts.isEmpty then return n
  let l := n.line
  let t := leaf l
  if n.kind == "domain" && n.word 0 == "set" then
    return .mk "domain" l #[t "Int", t "[", t "0", t "..", n.arg 4, t "]"]
  if n.kind == "atom" && ["contains","size"].contains (n.word 0) && n.parts.size > 1 then
    let args := n.all "expr"
    let size := n.word 0 == "size"
    ensure n (args.length == (if size then 1 else 2)) "wrong set operation arity"
    let (owner,s) ← projection shapes args.head!
    if size then return ref l owner s.count
    return member s owner args[1]! s.cap
  if n.kind == "fields" then
    let mut fs := []
    for field in n.all "field" do
      if let some s := shapes.find? (fun s => s.name == field.word 0 && s.ty == field.word 2) then
        let mk := fun f ty => Node.mk "field" field.line #[t f,t ":",t ty]
        fs := fs ++ [mk s.count s.ty] ++ s.indices.map fun i => mk (s.slot i) s.key
      else fs := fs ++ [field]
    return .mk "fields" l (fs.intersperse (t ",")).toArray
  if n.kind == "record" && n.has "arguments" then
    let mut args := []
    for a in (n.one "arguments").all "argument" do
      if let some s := shapes.find? (·.name == a.word 0) then
        args := args ++ (← update shapes s a)
      else args := args ++ [a]
    let body := [t "("] ++ args.intersperse (t ",") ++ [t ")"]
    return .mk "record" l #[n.arg 0, .mk "arguments" l body.toArray]
  return n

private def distinct (s : Shape) (v : Node) : Node := Id.run do
  let l := v.line
  let t := leaf l
  let field := ref l "state"
  let mut checks := []
  for j in s.indices do
    for i in [:j] do
      checks := bin (bin (field s.count) "<=" (num l j)) "or"
        (bin (field (s.slot i)) "!=" (field (s.slot j))) :: checks
  let test := checks.drop 1 |>.foldl (bin · "and" ·) checks.head!
  let name := "Distinct" ++ v.word 0 ++ s.name.capitalize
  .mk "annotation" l #[.mk "invariant" l #[t "invariant", t name, t "{", t "in",
    .mk "tags" l #[v.arg 0], t "always", test, t "}"]]

def expand (unit : Node) : Check Node := do
  let decls := unit.all "declaration"
  let types := decls.filter fun d => d.has "domain" && (d.one "domain").word 0 == "set"
  if types.isEmpty then return unit
  let p := unit.one "process"
  let fields := fun (v : Node) => (v.one "fields").all "field"
  let states := p.all "variant"
  let stateFields := states.flatMap fields
  let ports := (decls.flatMap (·.all "variant")).flatMap fields
  let tokens := Node.fold (α := List String) (fun k _ xs => if xs.isEmpty then [k] else xs.flatten) unit
  let mut shapes : List Shape := []
  let mut extra := #[]
  for d in types do
    let dom := d.one "domain"
    let cap := (numeral (dom.word 4)).getD 0
    let key := dom.word 2
    let ty := d.word 1
    ensure d (cap > 0 && cap <= 16) "set capacity must be 1..16"
    ensure d (decls.any fun a => a.word 0 == "key" && a.word 1 == key) "set requires a key type"
    ensure d (!(ports ++ p.all "field").any fun f => f.word 2 == ty) "sets are state fields only"
    for v in states do
      for f in fields v do
        if f.word 2 != ty then continue
        let s : Shape := ⟨f.word 0,ty,key,cap⟩
        ensure f (!(p.all "field").any fun g => g.word 0 == s.name) "fixed field redeclared"
        ensure f (!stateFields.any fun g => g.word 0 == s.name && g.word 2 != ty)
          "inconsistent state set field type"
        ensure f (!(s.count :: s.indices.map s.slot).any tokens.contains)
          s!"reserved storage name for set {s.name}"
        if !shapes.any (·.name == s.name) then shapes := s :: shapes
        if cap > 1 then extra := extra.push (distinct s v)
  let expanded ← Node.fold (α := Check Node) (fun k l children => do
    let parts ← children.mapM id
    rewrite shapes (.mk k l parts.toArray)) unit
  return .mk unit.kind unit.line (expanded.parts ++ extra)

end Fox.Sets
