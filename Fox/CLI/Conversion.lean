import Fox.CLI.Diff.Exact
import Fox.Migration.Conversion
import Fox.Migration.Coordinates

namespace Fox.CLI.Conversion
open Fox.Migration.Conversion Fox.Equivalence

-- Only a private representation may change. In particular switching two
-- labels with equal storage bounds would change a public payload.
private def declarations (unit : Node) :=
  (unit.all "declaration").map Node.spelling

def compatible (a b : DecisionPolicy) (n : Node) (old target : Nat) : Check Unit := do
  let process := a.root.one "process"
  let other := b.root.one "process"
  ensure n ((n.arg 1).text == a.program.name && a.program.name == b.program.name &&
    n.word 3 == process.word 1 && n.word 3 == other.word 1 && process.word 3 == other.word 3)
    "the conversion must name both processes with the same routing key"
  ensure n (numeral (n.word 5) == some old && numeral (n.word 7) == some target)
    "the conversion is for different editions"
  ensure n (declarations a.root == declarations b.root && a.program.fixed == b.program.fixed &&
    a.program.events == b.program.events && a.program.sinks == b.program.sinks &&
    a.machine.canUndo == b.machine.canUndo)
    "keep declarations, fixed fields, public ports and undo capability unchanged"

-- The migration expression language reuses the process type checker.
-- Do not interpret a decimal or enum via its private integer representation.
private def privateFields (p : DecisionPolicy) : Bool :=
  let names := (p.root.all "declaration").filterMap fun d =>
    if d.word 0 == "type" && (d.one "domain").word 0 == "Int" then some (d.word 1) else none
  p.program.states.all fun (_,fs) => fs.all fun (_,ty) => names.contains ty

def supported (a b : DecisionPolicy) : Check Unit := do
  unless privateFields a && privateFields b do
    throw "Versioned conversions require bounded Int state fields."


private def bind (a b : Program) (clause : Node) : Check Migration.Conversion.Rule := do
  let pat := clause.one "pattern"
  let tag := pat.word 0
  let fs ← lookup pat a.states tag
  let mut env := scope "state" fs
  let mut bound := []
  for binding in (pat.one "bindings").all "binding" do
    let field := binding.word 0
    bound ← insert binding bound field ()
    env ← insert binding env binding.parts.back!.kind (← lookup binding env ("state." ++ field))
  let condition ← if clause.has "when" then predicate a.toSchemaSet env (clause.one "expr")
    else pure Expr.yes
  let fixed ← a.fixedEnv tag env pat
  let target ← construct b.toSchemaSet b.states env fixed (clause.one "record")
  return ⟨tag,condition,target⟩

structure Plan where
  rules : List Migration.Conversion.Rule
  domain : List Record
  rows : Rows
  verified : exactOn rules domain rows

def parse (a b : Program) (n : Node) :=
  (n.all "conversion").mapM (bind a b)

-- Only a single unconditional expression defines a template. A split
-- still needs the pointwise proof below, including all unused records.
def templates (a : Program) (rules : List Migration.Conversion.Rule) : Option (Table Record) :=
  a.states.mapM fun (tag,fs) => do
    let matchesTag := rules.filter (·.tag == tag)
    if tag == "fresh" || matchesTag.isEmpty then return (tag,Migration.Coordinates.source tag fs)
    let [r] := matchesTag | none
    guard (r.condition = Expr.yes)
    return (tag,r.target)

def compile (a b : DecisionPolicy) (rules : List Migration.Conversion.Rule) : Check Plan := do
  let domain := (records a.program).filter (fun r => (a.program.inv r.tag).holds (r.assignment "state"))
  let mut rows : Rows := []
  for r in domain do
    let label := fun (_ : Unit) => (recordOf a.program a.types [] a.program.states "state" r).toOption.map
      (·.compress) |>.getD r.tag
    let [t] := select rules r | throw s!"Expected exactly one conversion for {label ()}."
    if rows.any (fun (_,v) => Decidable.decide (t = v)) then throw s!"Conversion merges records at {label ()}."
    let fields ← encodeFields b.program b.types b.program.states [] t
    let (value,_) ← stateOf b.program b.types [] t.tag fields
    unless value = t do throw s!"Converted record changes on reload at {label ()}."
    rows := (r,t) :: rows
  if ok : exactOn rules domain rows then return ⟨rules,domain,rows,ok⟩
  throw "The conversion does not round-trip on the old domain."

end Fox.CLI.Conversion
