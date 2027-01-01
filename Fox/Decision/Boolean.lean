import Fox.Decision.Language

/- Boolean fields use the same two-valued storage in decisions, flows,
   extracted code and proofs. A read produces a predicate. A write accepts
   only a predicate and produces a numeric term, including in requests. -/
namespace Fox.Boolean

def storage := "FoxBoolean"

private def leaf (l : Nat) (k : String) : Node := .mk k l #[]

private def fields (unit : Node) : List Node :=
  let p := unit.one "process"
  let variants := p.all "variant" ++ (unit.all "declaration").flatMap (·.all "variant")
  p.all "field" ++ variants.flatMap (fun v => (v.one "fields").all "field")

def present (unit : Node) := (fields unit).any (·.word 2 == "Bool")

private def aliases (unit : Node) :=
  (Node.fold (α := String × Table String) (fun k _ parts =>
    let rows := if k == "binding" && !parts.isEmpty then [(parts.head!.1,parts.getLast!.1)] else parts.flatMap Prod.snd
    (k,rows)) unit).2

private def literal (l : Nat) (b : Bool) : Node :=
  .mk "atom" l #[leaf l (if b then "1" else "0")]

private def write (v : Node) : Node := Id.run do
  let l := v.line
  let t := leaf l
  if v.text == "true" || v.text == "false" then return literal l (v.text == "true")
  return .mk "atom" l #[t "(",t "if",v,t "then",literal l true,t "else",literal l false,t ")"]

private def lower (flags names : List String) (k : String) (l : Nat)
    (xs : List (Node × Bool)) : Node × Bool := Id.run do
  let parts := (xs.map Prod.fst).toArray
  let n := Node.mk k l parts
  let t := leaf l
  let negate := fun x => Node.mk "negation" l #[t "not",x]
  let both := fun x y => Node.mk "conjunction" l #[x,t "and",y]
  let select := fun p x y =>
    Node.mk "disjunction" l #[both p x,t "or",both (negate p) y]
  if xs.isEmpty then return (n,false)
  if k == "field" && n.word 2 == "Bool" then
    return (.mk k l (parts.set! 2 (t storage)),false)
  if k == "atom" then
    if (parts.size == 1 && names.contains (n.word 0)) ||
        (parts.size == 3 && n.word 1 == "." && flags.contains (n.word 2)) then
      return (.mk "expr" l #[n,t Core.Comparison.eq.symbol,literal l true],true)
    if n.word 0 == "(" && parts.size == 3 then return (n,xs[1]!.2)
    if n.word 0 == "(" && parts.size == 8 && xs[4]!.2 && xs[6]!.2 then
      return (select (n.arg 2) (n.arg 4) (n.arg 6),true)
    return (n,n.text == "true" || n.text == "false")
  if k == "argument" && parts.size == 3 && flags.contains (n.word 0) then
    return (.mk k l #[n.arg 0,t "=",.mk "expr" l #[write (n.arg 2)]],false)
  if k == "comparison" && parts.size == 3 && xs[0]!.2 && xs[2]!.2 then
    if let .ok rel := Core.Comparison.read (n.word 1) then
      if !rel.requiresOrder then
        let b := if rel == .eq then n.arg 2 else negate (n.arg 2)
        return (select (n.arg 0) b (negate b),true)
  if xs.length == 1 then return (n,xs.head!.2)
  return (n,["comparison","negation","conjunction","disjunction","expr"].contains k)

def expand (unit : Node) : Check Node := do
  if !present unit then return unit
  let fs := fields unit
  let flags := (fs.filter (·.word 2 == "Bool")).map (·.word 0)
  let others := (fs.filter (·.word 2 != "Bool")).map (·.word 0)
  let bindings := aliases unit
  let names := flags ++ (bindings.filter (fun b => flags.contains b.1)).map Prod.snd
  let ordinary := others ++ (bindings.filter (fun b => others.contains b.1)).map Prod.snd
  ensure unit (!names.any ordinary.contains) "ambiguous Boolean field or binding name"
  let used := Node.fold (α := Bool) (fun k _ children => k == storage || children.any id) unit
  ensure unit (!used) "FoxBoolean is reserved for Boolean storage"
  -- Policy parameters have a separate scope. They are type checked by
  -- Scalar even if a process field happens to have the same spelling.
  let parts := unit.parts.map fun part =>
    if part.kind == "policy" then part else (Node.fold (lower flags names) part).1
  let l := unit.line
  let t := leaf l
  let ty := Node.mk "domain" l #[(t "Int"),t "[",t "0",t "..",t "1",t "]"]
  let decl := Node.mk "declaration" l #[t "type",t storage,t "=",ty]
  return .mk "unit" l (parts.insertIdx! 2 decl)

end Fox.Boolean
