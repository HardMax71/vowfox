import Fox.CLI.Decision

/- Compare typed, one-step decisions. Check every positive witness again
   with the ordinary interpreter. This command produces no certificate. -/
namespace Fox.CLI.Diff
open Lean (toJson Json)
open Expr

structure Change where
  details : Json
  text : String

private def change (kind text : String) (data : List (String × Json) := []) : Change :=
  ⟨Json.mkObj ([("kind",toJson kind),("message",toJson text)] ++ data),text⟩

private def same : Answer → Answer → Expr
  | .reject a, .reject b => .truth (a == b)
  | .commit x xs, .commit y ys =>
    if x.tag == y.tag then conj (sameFields x.fields y.fields) (sameWork xs ys) else no
  | _, _ => no

private def differences (a b : Route) :=
  someOf (a.rules.flatMap fun x => b.rules.filterMap fun y =>
    if x.result == y.result then none
    else some (every [x.enabled, y.enabled, not' (same x.result y.result)]))

-- Keep token boundaries but discard whitespace, comments and locations.
private def wordsOf (n : Node) : List String :=
  n.fold fun k _ children => if children.isEmpty then [k] else children.flatten

private def declarations (m : Program) :=
  m.annotations.map fun n =>
    let name := if n.parts.size > 1 then n.word 1 else ""
    (n.kind ++ " " ++ name,wordsOf n)

private def shape (r : Report) : Check (String × String × Table String × List (List String)) := do
  let unit ← r.snapshot.surface
  let defs := (unit.all "declaration").filter fun n => !n.has "variant"
  let origins := (← r.snapshot.resolve).2
  return (r.program.name,(unit.one "process").word 3,origins,defs.map wordsOf)

private def witness (m : Program) (route : Route) (env : Assignment) : Record × Record :=
  let build (scope tag : String) (schema : Schema) :=
    (Record.mk tag (variables scope ((schema.lookup tag).getD []))).evaluate env
  (build "state" route.state m.states,build "event" route.event m.events)

private inductive Test where
  | decision
  | protection
  | claim (c : Claim)
  deriving Inhabited

private def explain (m n : Program) (route : Route) (test : Test) (env : Assignment) : Check Change := do
  let (s,e) := witness m route env
  let old ← decideStep m s e
  let new ← decideStep n s e
  let whereAt := concreteRecord s ++ " + " ++ concreteRecord e
  let fields := [("input",Diagnostic.inputJson m route env),
    ("before",Diagnostic.answerJson old),("after",Diagnostic.answerJson new)]
  match test with
  | .decision =>
    if old == new then throw "inconclusive: decision difference did not replay"
    return change "decision" (s!"{whereAt}: {concreteAnswer old} -> {concreteAnswer new}") fields
  | .protection =>
    let other ← n.route s.tag e.tag
    unless route.coverage.holds env && !other.coverage.holds env do
      throw "inconclusive: coverage difference did not replay"
    return change "weaker_coverage" (s!"{whereAt}: lost exact contract coverage") fields
  | .claim c =>
    unless c.condition.holds env && (c.met old).holds env && !(c.met new).holds env do
      throw "inconclusive: prior contract violation did not replay"
    return change "prior_contract" (s!"{whereAt}: violates the previous contract {c.label}")
      (("contract",toJson c.label) :: fields)

def compareReports (before after : Report) : IO (Array Change) := do
  let m := before.program
  let n := after.program
  let mut changes := #[]
  let old := declarations m
  let new := declarations n
  for (key,tokens) in old do
    if !new.contains (key,tokens) then
      let action := if (new.lookup key).isSome then "changed" else "removed"
      changes := changes.push (change "requirement" (key ++ " " ++ action)
        [("name",toJson key),("action",toJson action)])
  for (key,tokens) in new do
    if !old.contains (key,tokens) && !old.any (fun (k,v) => k == key && !new.contains (k,v)) then
      changes := changes.push (change "requirement" (key ++ " added")
        [("name",toJson key),("action",toJson "added")])
  if m.toSchemaSet != n.toSchemaSet || (← IO.ofExcept (shape before)) != (← IO.ofExcept (shape after)) then
    return changes.push (change "schema" "Different process names, types or layouts. Decisions were not compared.")
  for (state,_) in m.states do
    let x := m.timers.lookup state
    let y := n.timers.lookup state
    if x != y then
      let showMs := fun d : Option Nat => (d.map fun k => s!"{k} ms").getD "none"
      changes := changes.push (change "deadline" s!"{state}: deadline {showMs x} -> {showMs y}"
        [("state",toJson state),("beforeMs",toJson x),("afterMs",toJson y)])
  let mut tests : Array (Route × Test × Query) := #[]
  for a in m.routes do
    let some b := (n.route a.state a.event).toOption | continue -- only a removed timer
    if a.reversible != b.reversible then
      changes := changes.push (change "reversible" (a.title ++ ": undo eligibility changed"))
    if a.rules.map (fun x => (x.enabled,x.result)) != b.rules.map (fun x => (x.enabled,x.result)) then
      tests := tests.push (a,.decision,VC.exclude a "different decision" (differences a b))
      for c in a.claims do
        let mismatch := someOf (b.rules.map fun y => conj y.enabled (not' (c.met y.result)))
        tests := tests.push (a,.claim c,VC.exclude a "prior contract" (conj c.condition mismatch))
    if a.claims != b.claims then
      tests := tests.push (a,.protection,VC.exclude a "weaker coverage" (conj a.coverage (not' b.coverage)))
  let findings ← solve (tests.map (·.2.2))
  for (route,test,_) in tests, f in findings do
    if f.sat then changes := changes.push (← IO.ofExcept (explain m n route test f.values))
  return changes
end Fox.CLI.Diff
