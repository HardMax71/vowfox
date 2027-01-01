import Fox.CLI.Diff.Exact
import Fox.Decision.Traversal
import Fox.Migration.Conversion
import Fox.Migration.Guarded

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

structure Plan (rules : Migration.Guarded.Rules) where
  domain : List Record
  rows : Rows
  verified : exactOn rules domain rows

def parse (a b : Program) (n : Node) :=
  (n.all "conversion").mapM (bind a b)

-- Preserve occurrences. Two active clauses that yield the same target
-- still give a list of length two.
def Origin (a b : Program) (mapping : Node) (rules : Migration.Guarded.Rules)
    (r t : Record) : Prop :=
  let matching := rules.filter (·.tag == r.tag)
  if r.tag == "fresh" || matching.isEmpty then r = t
  else
    let env := r.assignment "state"
    ∃ rule, matching.filter (fun x => x.condition.holds env) = [rule] ∧
      rule.target.evaluate env = t ∧
      ∃ clause ∈ mapping.all "conversion", bind a b clause = .ok rule

theorem origin {a b mapping rules r t} (parsed : parse a b mapping = .ok rules)
    (one : select rules r = [t]) : Origin a b mapping rules r t := by
  unfold select at one
  unfold Origin
  by_cases fresh : (r.tag == "fresh") = true
  · simpa [fresh] using one
  by_cases empty : (rules.filter (·.tag == r.tag)).isEmpty = true
  · simpa [fresh,empty] using one
  simp only [fresh,empty,Bool.false_or,Bool.false_eq_true,ite_false] at one ⊢
  obtain ⟨rule,single,eq⟩ := List.map_eq_singleton_iff.mp one
  have mem := List.mem_filter.mp (single.symm ▸ List.mem_cons_self (a := rule) (l := []))
  exact ⟨rule,single,eq,((Check.traversed parsed).2 _).mp (List.mem_filter.mp mem.1).1⟩

-- The direct path needs no reasoning about guards.
def templates (a : Program) (rules : List Migration.Conversion.Rule) : Option (Table Record) :=
  a.states.mapM fun (tag,fs) => do
    let matchesTag := rules.filter (·.tag == tag)
    if tag == "fresh" || matchesTag.isEmpty then return (tag,Migration.Coordinates.source tag fs)
    let [r] := matchesTag | none
    guard (r.condition = Expr.yes)
    return (tag,r.target)

-- Look for one expression per state that agrees with all the guards.
-- The whole table is checked again after the tag correspondence is built.
def common (m : Program) (rules : Migration.Guarded.Rules) : Option (Table Record) := do
  let rows ← m.states.mapM fun (k,fs) => do
    let s := Migration.Coordinates.source k fs
    let xs := Migration.Guarded.choices rules s
    let candidates := (xs.map Prod.snd).eraseDups
    let some r := candidates.find? fun t =>
      Migration.Guarded.proves xs id t (Migration.Guarded.domain m s) | none
    return (k,r)
  guard (Migration.Guarded.realizes m rules rows)
  return rows

private def convertRows (a b : DecisionPolicy) (rules : Migration.Guarded.Rules)
    (domain : List Record) : Check Rows := do
  let label := fun r : Record => (recordOf a.program a.types [] a.program.states "state" r).toOption.map
    (·.compress) |>.getD r.tag
  let mut rows : Rows := []
  for r in domain do
    let [t] := select rules r | throw s!"Expected exactly one conversion for {label r}."
    if let some (s,_) := rows.find? (fun (_,v) => Decidable.decide (t = v)) then
      throw s!"Conversion merges records at {label s} and {label r}."
    let atRecord := fun msg => s!"Invalid target for {label r}. {msg}"
    let fields ← (encodeFields b.program b.types b.program.states [] t).mapError atRecord
    let (value,_) ← (stateOf b.program b.types [] t.tag fields).mapError atRecord
    unless value = t do throw s!"Converted record changes on reload at {label r}."
    rows := (r,t) :: rows
  return rows

-- Only a refutation can escape this function. Bound the partial products
-- before taking another field. The emitted rows use the real schema order.
def refute (a b : DecisionPolicy) (rules : Migration.Guarded.Rules) : Option String := Id.run do
  let mut rows := []
  for (tag,fs) in a.program.states do
    let cuts := ((rules.filter (·.tag == tag)).flatMap fun r =>
      Diff.Execution.literals r.condition).eraseDups.take 16
    let mut fields : List Values := [[]]
    for (name,d) in Ordinary.schema a.program fs do
      let vs := Diff.Execution.domainValues d cuts
      fields := (fields.flatMap fun prior => vs.map fun v => (name,Expr.num v)::prior).take payloadLimit
    for rev in fields do
      let r : Record := ⟨tag,rev.reverse⟩
      if (Fox.History.Cycle.validity a.program tag).holds (r.assignment "state") then
        rows := r::rows
      if rows.length ≥ payloadLimit then break
    if rows.length ≥ payloadLimit then break
  match convertRows a b rules rows.eraseDups with
  | .error msg => return some msg
  | .ok _ => return none

def compile (a b : DecisionPolicy) (rules : List Migration.Conversion.Rule) : Check (Plan rules) := do
  let domain := (records a.program).filter (fun r => (a.program.inv r.tag).holds (r.assignment "state"))
  let rows ← convertRows a b rules domain
  if ok : exactOn rules domain rows then return ⟨domain,rows,ok⟩
  throw "The conversion does not round-trip on the old domain."

end Fox.CLI.Conversion
