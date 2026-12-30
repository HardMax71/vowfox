import Fox.Migration.Review
import Fox.CLI.Diff
import Fox.Check.Solver

namespace Fox.CLI.Entitlements
open Lean (toJson Json)
open Fox.Migration Fox.Migration.Entitlement Fox.Equivalence Recorded

structure Contract where
  rules : Rules
  queries : Array Query
  identity : Json

-- A useful binary condition can change truth when either argument alone
-- varies. Require a replayed example of each change inside the declared type.
private def sensitive (domain : Domain) (c : Clause) (side : String) : Query :=
  let bounds := ["oldValue","newValue","alternative"].map fun x => domain.bounds (.var x)
  let other := c.test.subst [(side,.var "alternative")]
  ⟨s!"{c.name} does not depend on {side} within its declared range",
    Expr.every (c.test :: Expr.not' other :: bounds),true⟩

private def fieldType (r : Report) (unit c : Node) (port field : String) : Check (String × Domain) := do
  let fields ← lookup c r.program.sinks port
  let ty ← lookup c fields field
  let int := (unit.all "declaration").any fun d =>
    d.word 0 == "type" && d.word 1 == ty && (d.one "domain").word 0 == "Int"
  ensure c int s!"{port}.{field} requires a declared Int quantity"
  return (ty,← lookup c r.program.types ty)

def bind (a b : Report) (raw : Json) (source : String) : Check Contract := do
  let n ← Parser.parse source
  ensure n (n.kind == "migration" && n.has "entitlement") "expected migration entitlements"
  let l ← a.snapshot.surface
  let r ← b.snapshot.surface
  let name := (n.arg 1).text
  let process := n.word 3
  ensure n (name == a.program.name && name == b.program.name &&
    (l.one "process").word 1 == process && (r.one "process").word 1 == process)
    "the contract must name both processes"
  let fromEdition : Nat ← readAs (← raw.getObjVal? "reviewed") "edition"
  let target : Nat ← readAs raw "targetEdition"
  ensure n (numeral (n.word 5) == some fromEdition && numeral (n.word 7) == some target)
    "the contract is for different editions"
  let mut rules : Rules := []
  let mut queries := #[]
  let mut clauses := #[]
  for c in n.all "entitlement" do
    let label := c.word 1
    let port := (c.one "port").text
    let field := c.word 6
    let prior := c.word 8
    ensure c (!rules.any (·.2.name == label)) s!"duplicate contract {label}"
    let (ty,d) ← fieldType a l c port field
    ensure c ((← fieldType b r c port field) == (ty,d)) "the field type changed"
    let env := [(prior,(Expr.var "oldValue",ty)),("next." ++ field,(Expr.var "newValue",ty))]
    let test ← predicate a.program.toSchemaSet env (c.one "expr")
    ensure c (test.names.contains "oldValue" && test.names.contains "newValue")
      s!"{label} must relate {prior} and next.{field}"
    let rule : Clause := ⟨label,field,test⟩
    rules ← insert c rules port rule
    queries := (queries.push (sensitive d rule "oldValue")).push (sensitive d rule "newValue")
    let tokens := (c.one "expr").fold fun k _ children => if children.isEmpty then [k] else children.flatten
    let condition := (String.intercalate " " tokens).replace "next . " "next."
    clauses := clauses.push (Json.mkObj [("name",toJson label),("port",toJson port),("field",toJson field),
      ("prior",toJson prior),("ensuring",toJson condition)])
  return ⟨rules,queries,Json.mkObj [("module",toJson name),("process",toJson process),
    ("fromEdition",toJson fromEdition),("targetEdition",toJson target),("clauses",.arr clauses)]⟩

-- Closure also considers ages earlier than a holder's saved age. For
-- non-vacuity, follow only feasible old turns. At each frame we can wait
-- until the first overdue millisecond. An earlier arrival covers a later one.
def unused (m : Ordinary.Model) (es : List Ordinary.Event) (rules : Rules)
    (rows : Table (Review.Row Ordinary.State)) : Check (List String) := do
  let mut missing := rules
  let mut todo : Array (Ordinary.State × Nat) := #[]
  for (_,row) in rows do
    let age : Nat ← readAs (← Json.parse row.wire) "ageMs"
    if !todo.any (fun (s,n) => Decidable.decide (s = row.root) && n ≤ age) then
      todo := todo.push (row.root,age)
  let mut edges := 0
  for i in [:edgeLimit] do
    let some (s,n) := todo[i]? | break
    let later := (m.delay s.current).toList.filterMap fun d => if n ≤ d then some (d+1) else none
    for age in n :: later do
      for e in es do
        if edges ≥ edgeLimit then return missing.map (·.2.name)
        edges := edges + 1
        let some ((answers,entered),t) := Ordinary.call m s (age,e) | continue
        for w in answers.flatMap Fox.Result.work do
          missing := missing.filter (·.1 != w.tag)
        if missing.isEmpty then return []
        let elapsed := age - entered
        if !todo.any (fun (u,k) => Decidable.decide (u = t) && k ≤ elapsed) then
          todo := todo.push (t,elapsed)
  return missing.map (·.2.name)

-- Reconstruct the actual typed turns, even when the first permitted
-- difference precedes a later violation with identical wire replies.
private def comparisons (rules : Rules) (l r : List Answer) : Array Json := Id.run do
  let mut checks := #[]
  for (a,b) in l.zip r, i in [:l.length] do
    for (x,y) in a.work.zip b.work, j in [:a.work.length] do
      let some c := rules.lookup x.tag | continue
      if x.tag != y.tag then continue
      let some (u,_) := split c.field x | continue
      let some (v,_) := split c.field y | continue
      checks := checks.push <| Json.mkObj [("contract",toJson c.name),("port",toJson x.tag),
        ("field",toJson c.field),("answerIndex",toJson i),("workIndex",toJson j),
        ("before",toJson u),("after",toJson v),("satisfied",toJson (c.accepts u v))]
  return checks

def replay (a b : DecisionPolicy) (rules : Rules) (row : Review.Row Ordinary.State)
    (path : List (Nat × Ordinary.Event)) : Check Json := do
  let saved ← Json.parse row.wire
  let some inputs := Diff.Exact.ordinaryWord a path row.root (← readAs saved "ageMs") |
    throw "No live input"
  let pair : Diff.Execution.Pair := ⟨.ordinary a,.ordinary b,0⟩
  let mut pos : Diff.Execution.Position := ({saved},{saved})
  let mut steps := #[]
  for x in inputs do
    let left := pos.1.request x
    let right := pos.2.request x
    let (before,l) ← decideTurn a false left
    let (after,r) ← decideTurn b false right
    let wire : Diff.Execution.Row := ⟨x,left,right,.ok before,.ok after⟩
    let checks := comparisons rules l.answers r.answers
    let step := (Diff.Execution.stepJson pair wire).setObjVal! "comparisons" (.arr checks)
    steps := steps.push step
    let nextState := Entitlement.next rules (some (Ordinary.observe l)) (some (Ordinary.observe r))
    if nextState.isNone || a.machine.delay l.frame.current != b.machine.delay r.frame.current then
      let violation := (checks.find? (fun c => c.getObjValD "satisfied" == toJson false)).getD
        (Json.mkObj [("kind",toJson "protected observation")])
      return Json.mkObj [("steps",.arr steps),("violation",violation)]
    let some advanced := Diff.Execution.advance pos wire | throw "Cannot advance replay."
    pos := advanced
  throw "No breach on replay."

end Fox.CLI.Entitlements
