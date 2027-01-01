import Fox.Decision.Scalar

/- Collections use a count and bounded slots. Only the occupied prefix matters.
   The expansion is shared by source replay and independent code recovery.
   A range obligation catches overflow and an invariant catches duplicates. -/
namespace Fox.Collections

private structure Shape where
  name : String
  ty : String
  key : String
  cap : Nat
  kind : String
  deriving Inhabited

private def Shape.count (s : Shape) := s.name ++ "Count"
private def Shape.slot (s : Shape) (i : Nat) := s.name ++ (if s.kind == "set" then "Key" else "Item") ++ toString (i+1)
private def Shape.indices (s : Shape) := List.range s.cap

/-- Storage labels used by live migrations of expanded fields. -/
def storageNames (domain : Node) (field : String) : List String := Id.run do
  if domain.parts.isEmpty || !["set","optional","sequence"].contains (domain.word 0) then
    return [field]
  let kind := domain.word 0
  let cap := if kind == "optional" then 1 else (numeral (domain.word 4)).getD 0
  if cap > 16 then return []
  let shape : Shape := ⟨field,"",domain.word 2,cap,kind⟩
  return shape.count :: shape.indices.map shape.slot

open Scalar (num choose)
open Core (Comparison)
private abbrev leaf := Scalar.token
private abbrev bin := Scalar.binary
private def ref (l : Nat) (owner f : String) : Node :=
  .mk "atom" l #[leaf l owner,leaf l ".",leaf l f]

private def unbox (n : Node) : Node := Id.run do
  let mut a := n
  for _ in [:n.depth] do
    if a.parts.size != 1 || a.kind == "atom" then break
    a := a.arg 0
  return a

private def member (s : Shape) (owner : String) (x : Node) (limit : Nat) : Node :=
  let field := ref x.line owner
  let tests := (List.range limit).map fun i =>
    bin (bin (field s.count) Comparison.gt.symbol (num x.line i)) "and" (bin (field (s.slot i)) Comparison.eq.symbol x)
  tests.drop 1 |>.foldl (bin · "or" ·) tests.head!

private def projection (shapes : List Shape) (n : Node) : Check (String × Shape) := do
  let a := unbox n
  ensure a (a.kind == "atom" && a.parts.size == 3 && a.word 1 == "." &&
      ["state","next","event"].contains (a.word 0)) "expected a qualified collection field"
  let some s := shapes.find? (·.name == a.word 2) | throw s!"line {n.line}: unknown collection {a.text}"
  return (a.word 0,s)

private def update (shapes : List Shape) (s : Shape) (a : Node) : Check (List Node) := do
  ensure a (a.parts.size == 3) "collection update needs an explicit value"
  let l := a.line
  let t := leaf l
  let arg := fun f v => Node.mk "argument" l #[t f,t "=", .mk "expr" l #[v]]
  let n := unbox (a.arg 2)
  let args := n.all "expr"
  let op := n.word 0
  let optional := s.kind == "optional"
  let sequence := s.kind == "sequence"
  let empty := if optional then "none" else "empty"
  let init := if optional then "some" else if sequence then "items" else "members"
  if op == empty || op == init then
    ensure a (!args.isEmpty && args.length <= s.cap && (op != empty || args.length == 1))
      s!"{empty} needs one padding value, {init} needs one to {s.cap} values"
    let count := if op == empty then 0 else args.length
    return arg s.count (num l count) :: s.indices.map fun i =>
      arg (s.slot i) (args[i]?.getD (if sequence then args.getLast! else args.head!))
  let copy := ["state","event"].contains op
  let valid := if sequence then (op == "append" && args.length == 2) ||
      (op == "tail" && args.length == 1)
    else s.kind == "set" && ["insert","remove"].contains op && args.length == 2
  ensure a (copy || valid) s!"invalid {s.kind} update, expected {empty}, {init}, a copy or a supported update"
  let (owner,src) ← projection shapes (if copy then n else args.head!)
  ensure a (owner != "next" && src.ty == s.ty) "collection update needs the same input type"
  let f := ref l owner
  let count := f src.count
  let slot := fun i => f (src.slot i)
  if copy then return arg s.count count :: s.indices.map fun i => arg (s.slot i) (slot i)
  if sequence then
    -- Out-of-range counts are rejected by the ordinary output obligations.
    let push := op == "append"
    let next := bin count (if push then "+" else "-") (num l 1)
    return arg s.count next :: s.indices.map fun i =>
      let v := if push then choose (bin count Comparison.le.symbol (num l i)) args[1]! (slot i)
        else slot (min (i+1) (s.cap-1))
      arg (s.slot i) v
  let key := args[1]!
  let found := member src owner key s.cap
  let add := op == "insert"
  let next := if add then choose found count (bin count "+" (num l 1))
    else choose found (bin count "-" (num l 1)) count
  return arg s.count next :: s.indices.map fun i =>
    -- A repeated insertion must preserve even the unused slots. Otherwise
    -- an exact record contract could distinguish the retry from a no-op.
    let free := bin count Comparison.eq.symbol (num l i)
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
  if n.kind == "domain" && ["set","optional","sequence"].contains (n.word 0) then
    return Scalar.integer l 0 (if n.word 0 == "optional" then 1 else (numeral (n.word 4)).get!)
  if n.kind == "atom" && n.parts.size > 1 &&
      ["contains","size","present","valueOr","atOr"].contains (n.word 0) then
    let args := n.all "expr"
    let op := n.word 0
    let arity := if op == "atOr" then 3 else if ["valueOr","contains"].contains op then 2 else 1
    ensure n (args.length == arity) s!"{op} expects {arity} arguments"
    let (owner,s) ← projection shapes args.head!
    let count := ref l owner s.count
    if op == "size" then return count
    if op == "contains" then return member s owner args[1]! s.cap
    if op == "atOr" then
      let some i := numeral args[1]!.text | throw s!"line {l}: expected a literal index"
      ensure n (s.kind == "sequence" && i < s.cap) "expected sequence index within capacity"
      return choose (bin count Comparison.gt.symbol (num l i)) (ref l owner (s.slot i)) args[2]!
    ensure n (s.kind == "optional") "expected an optional field"
    let test := bin count Comparison.eq.symbol (num l 1)
    if op == "present" then return test
    return choose test (ref l owner (s.slot 0)) args[1]!
  if n.kind == "binding" && shapes.any (·.name == n.word 0) then
    throw s!"line {l}: use a qualified collection field without binding it"
  if n.kind == "fields" then
    let mut fs := []
    for field in n.all "field" do
      if let some s := shapes.find? (fun s => s.name == field.word 0 && s.ty == field.word 2) then
        let mk := fun f ty => Node.mk "field" field.line #[t f,t ":",t ty]
        fs := fs ++ [mk s.count s.ty] ++ s.indices.map fun i => mk (s.slot i) s.key
      else fs := fs ++ [field]
    return .mk "fields" l (fs.intersperse (t ",")).toArray
  if (n.kind == "record" || n.kind == "request") && n.has "arguments" then
    let mut args := []
    for a in (n.one "arguments").all "argument" do
      if let some s := shapes.find? (·.name == a.word 0) then
        args := args ++ (← update shapes s a)
      else args := args ++ [a]
    let body := [t "("] ++ args.intersperse (t ",") ++ [t ")"]
    return .mk n.kind l #[n.arg 0, .mk "arguments" l body.toArray]
  return n

private def distinct (s : Shape) (v : Node) : Node := Id.run do
  let l := v.line
  let t := leaf l
  let field := ref l "state"
  let mut checks := []
  for j in s.indices do
    for i in [:j] do
      checks := bin (bin (field s.count) Comparison.le.symbol (num l j)) "or"
        (bin (field (s.slot i)) Comparison.ne.symbol (field (s.slot j))) :: checks
  let test := checks.drop 1 |>.foldl (bin · "and" ·) checks.head!
  let name := "Distinct" ++ v.word 0 ++ s.name.capitalize
  .mk "annotation" l #[.mk "invariant" l #[t "invariant", t name, t "{", t "in",
    .mk "tags" l #[v.arg 0], t "always", test, t "}"]]

def expand (unit : Node) : Check Node := do
  let decls := unit.all "declaration"
  let composite := fun (d : Node) => d.has "domain" &&
    ["set","optional","sequence"].contains ((d.one "domain").word 0)
  let types := decls.filter composite
  if types.isEmpty then return unit
  let p := unit.one "process"
  let fields := fun (v : Node) => (v.one "fields").all "field"
  let states := p.all "variant"
  let ports := decls.flatMap (·.all "variant")
  let fs := ((states ++ ports).flatMap fields) ++ p.all "field"
  let tokens := Node.fold (α := List String) (fun k _ xs => if xs.isEmpty then [k] else xs.flatten) unit
  let mut shapes : List Shape := []
  let mut extra := #[]
  for d in types do
    let dom := d.one "domain"
    let kind := dom.word 0
    let cap := if kind == "optional" then 1 else (numeral (dom.word 4)).getD 0
    let key := dom.word 2
    let ty := d.word 1
    ensure d (cap > 0 && cap <= 16) s!"{kind} capacity must be 1..16"
    let some element := decls.find? (fun a => a.word 1 == key && !a.has "variant" && !composite a)
      | throw s!"line {dom.line}: expected scalar element type {key}"
    if kind == "set" then
      ensure d (element.word 0 == "key") "set requires a key type"
      ensure d (!(ports.flatMap fields).any fun f => f.word 2 == ty) "sets are state fields only"
    ensure d (!(p.all "field").any fun f => f.word 2 == ty) "fixed collections are unsupported"
    for policy in unit.all "policy" do
      ensure policy (policy.word 6 != ty && !(fields policy).any (·.word 2 == ty))
        "policy parameters and results must be scalar"
    for v in states ++ ports do
      for f in fields v do
        if f.word 2 != ty then continue
        let s : Shape := ⟨f.word 0,ty,key,cap,kind⟩
        ensure f (!fs.any fun g => g.word 0 == s.name && g.word 2 != ty)
          "inconsistent collection field type"
        ensure f (!(s.count :: s.indices.map s.slot).any tokens.contains)
          s!"reserved storage name for collection {s.name}"
        if !shapes.any (·.name == s.name) then shapes := s :: shapes
        if kind == "set" && cap > 1 then extra := extra.push (distinct s v)
  let expanded ← Node.fold (α := Check Node) (fun k l children => do
    let parts ← children.mapM id
    rewrite shapes (.mk k l parts.toArray)) unit
  return .mk unit.kind unit.line (expanded.parts ++ extra)

end Fox.Collections
