import Fox.Migration.Review
import Fox.Migration.Entitlement.Cycle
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
    let window ← if c.has "case" then pure Window.running else if c.has "per" then do
      let some size := numeral (c.word 11) | throw "expected a request count"
      ensure c (size ≥ 2) "a request group needs at least two requests"
      pure (Window.group size)
    else pure Window.each
    let range ← match window with
      | .group size => do
        let .number lo hi := d | throw "expected an Int quantity"
        pure (Domain.number (size*lo) (size*hi))
      -- A running clause must already be sensitive at the first credit.
      | _ => pure d
    let rule : Clause := ⟨label,field,test,window⟩
    rules ← insert c rules port rule
    queries := (queries.push (sensitive range rule "oldValue")).push (sensitive range rule "newValue")
    let tokens := (c.one "expr").spelling
    let condition := (String.intercalate " " tokens).replace "next . " "next."
    let clause := Json.mkObj [("name",toJson label),("port",toJson port),("field",toJson field),
      ("prior",toJson prior),("ensuring",toJson condition)]
    clauses := clauses.push (match window with
      | .group size => clause.setObjVal! "perRequests" (toJson size)
      | .running => clause.setObjVal! "everyPrefix" (toJson true)
      | .each => clause)
  return ⟨rules,queries,Json.mkObj [("module",toJson name),("process",toJson process),
    ("fromEdition",toJson fromEdition),("targetEdition",toJson target),("clauses",.arr clauses)]⟩

-- Closure also considers ages earlier than a holder's saved age. For
-- non-vacuity, follow only feasible old turns. At each frame we can wait
-- until the first overdue millisecond. An earlier arrival covers a later one.
def unused (m : Ordinary.Model) (es : List Ordinary.Event) (rules : Rules)
    (rows : Table (Review.Row Ordinary.State)) : Check (List String) := do
  let mut missing := rules
  -- A group must complete on one feasible path of one case. Count its
  -- requests independently of the amounts used in the safety proof.
  let mut todo : Array (Ordinary.State × Nat × Table Nat) := #[]
  for (_,row) in rows do
    let age : Nat ← readAs (← Json.parse row.wire) "ageMs"
    if !todo.any (fun (s,n,_) => Decidable.decide (s = row.root) && n ≤ age) then
      todo := todo.push (row.root,age,[])
  let mut edges := 0
  for i in [:edgeLimit] do
    let some (s,n,seen) := todo[i]? | break
    let later := (m.delay s.current).toList.filterMap fun d => if n ≤ d then some (d+1) else none
    for age in n :: later do
      for e in es do
        if edges ≥ edgeLimit then return missing.map (·.2.name)
        edges := edges + 1
        let some ((answers,entered),t) := Ordinary.call m s (age,e) | continue
        let mut reached := seen
        for w in answers.flatMap Fox.Result.work do
          let some c := missing.lookup w.tag | continue
          let hits := (reached.lookup w.tag).getD 0 + 1
          reached := reached.filter (·.1 != w.tag)
          if dueNow c {count := hits} then
            missing := missing.filter (·.1 != w.tag)
          else
            reached := (w.tag,hits) :: reached
        if missing.isEmpty then return []
        let elapsed := age - entered
        if !todo.any (fun (u,k,ports) => Decidable.decide (u = t) && ports == reached && k ≤ elapsed) then
          todo := todo.push (t,elapsed,reached)
  return missing.map (·.2.name)

-- Reconstruct the actual typed turns, even when the first permitted
-- difference precedes a later violation with identical wire replies.
private def comparisons (rules : Rules) (due : Pending) (l r : List Answer) : Array Json := Id.run do
  let mut checks := #[]
  let mut pending := due
  for (a,b) in l.zip r, i in [:l.length] do
    for (x,y) in a.work.zip b.work, j in [:a.work.length] do
      let some c := rules.lookup x.tag | continue
      if x.tag != y.tag then continue
      let some (u,_) := split c.field x | continue
      let some (v,_) := split c.field y | continue
      let atWork := [("contract",toJson c.name),("port",toJson x.tag),("field",toJson c.field),
        ("answerIndex",toJson i),("workIndex",toJson j)]
      let result := fun (old new : Int) => [("before",toJson old),("after",toJson new),
        ("satisfied",toJson (c.accepts old new))]
      let prior := atPort pending x.tag
      let total := prior.add (u,v)
      pending := store pending x.tag (carry c total)
      if !dueNow c total then
        checks := checks.push (Json.mkObj (atWork ++ [("pending",toJson true),
          ("count",toJson total.count),("before",toJson u),("after",toJson v)]))
        continue
      let detail := match c.window with
        | .each => []
        | .group 2 => [("perRequests",toJson 2),("firstBefore",toJson prior.prior),
            ("firstAfter",toJson prior.proposed)]
        | .group n => [("perRequests",toJson n)]
        | .running => [("everyPrefix",toJson true),("requestBefore",toJson u),("requestAfter",toJson v)]
      checks := checks.push (Json.mkObj (atWork ++ result total.prior total.proposed ++ detail))
  return checks

-- Always use actual sums for counterexamples. A conservative surplus
-- bound may withhold a proof but cannot create a replayable violation.
private def replayInputs (a b : DecisionPolicy) (rules : Rules) (saved : Json) (initial : Pending)
    (inputs : List Diff.Execution.Input) (expected : Option Loss.Deficit := none) : Check Json := do
  let pair : Diff.Execution.Pair := ⟨.ordinary a,.ordinary b,0⟩
  let mut pos : Diff.Execution.Position := ({saved},{saved})
  let mut steps := #[]
  let mut due := initial
  let mut credits := 0
  for x in inputs do
    let left := pos.1.request x
    let right := pos.2.request x
    let (before,l) ← decideTurn a false left
    let (after,r) ← decideTurn b false right
    let wire : Diff.Execution.Row := ⟨x,left,right,.ok before,.ok after⟩
    let checks := comparisons rules due l.answers r.answers
    let step := (Diff.Execution.stepJson pair wire).setObjVal! "comparisons" (.arr checks)
    steps := steps.push step
    let nextState := Entitlement.advance rules due (some (Ordinary.observe l)) (some (Ordinary.observe r)) .exact
    let some (_,rest) := nextState.filter (fun _ =>
        a.machine.delay l.frame.current == b.machine.delay r.frame.current) | do
      let failed := fun (c : Json) => c.getObjValD "satisfied" == toJson false
      let violation := (checks.find? failed).getD
        (Json.mkObj [("kind",toJson "protected observation")])
      let witness := Json.mkObj [("steps",.arr steps),("violation",violation)]
      let some d := expected | return witness
      -- A single floor yields one comparison per credit. Require the
      -- independent wire replay to reach the very same failing prefix.
      let some i := checks.findIdx? failed | throw "No shortfall on wire replay."
      unless steps.size == inputs.length && credits+i+1 == d.credit &&
          violation.getObjValD "before" == toJson d.prior &&
          violation.getObjValD "after" == toJson d.proposed do
        throw "The timed runs and the wire replay disagree."
      return witness.setObjVal! "creditNumber" (toJson d.credit)
    credits := credits + checks.size
    let some advanced := Diff.Execution.advance pos wire | throw "Cannot advance replay."
    due := rest
    pos := advanced
  throw "No breach on replay."

def replay (a b : DecisionPolicy) (rules : Rules) (row : Review.Row Tracked)
    (path : List (Nat × Ordinary.Event)) : Check Json := do
  let saved ← Json.parse row.wire
  let some inputs := Diff.Exact.ordinaryWord a path row.root.1 (← readAs saved "ageMs") |
    throw "No live input"
  replayInputs a b rules saved row.root.2 inputs

-- A failed search can never authorise a replacement. Preserve the earlier
-- inconclusive result unless both typed execution and wire replay agree.
def lateLoss (a b : DecisionPolicy) (rules : Rules) (es : List Ordinary.Event)
    (row : Review.Row Ordinary.State) : Option Json := do
  let saved ← (Json.parse row.wire).toOption
  let age ← (readAs (α := Nat) saved "ageMs").toOption
  let root := (row.root,age)
  let selected ← Cycle.plan rules a.machine b.machine es root
  let path := selected.word
  let hit ← Loss.verify rules a.machine b.machine root path
  let inputs ← path.mapM fun (dt,e) => do
    return Diff.Execution.Input.mk 0 dt (← Diff.Exact.ordinaryEvent a e.val)
  let witness ← (replayInputs a b rules saved [] inputs (some hit.val)).toOption
  let search := Json.mkObj [("edgeVisits",toJson selected.visits),("maxEdgeVisits",toJson Cycle.visitLimit),
    ("maxCalls",toJson Cycle.callLimit),("cycleFallback",toJson selected.fallback)]
  return witness.setObjVal! "pathSearch" search

end Fox.CLI.Entitlements
