import Fox.CLI.Diff.Exact

/- Compare typed, one-step decisions. Check every positive witness again
   with the ordinary interpreter. This command produces no certificate. -/
namespace Fox.CLI.Diff
open Lean (toJson Json)
open Expr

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

def sourceShape (snapshot : Snapshot) (name : String) : Check (String × String × Table String × List (List String)) := do
  let unit ← snapshot.surface
  let defs := (unit.all "declaration").filter fun n => !n.has "variant"
  let origins := (← snapshot.resolve).2
  return (name,(unit.one "process").word 3,origins,defs.map wordsOf)

def shape (r : Report) := sourceShape r.snapshot r.program.name

def exactProcesses (a b : Report) : Check (Array Json ⊕ Change) := do
  unless (← shape a) == (← shape b) do
    throw "Process names, type declarations or nominal type origins differ."
  Exact.compare (← Portable.prepare a.snapshot.source a.snapshot.libraries)
    (← Portable.prepare b.snapshot.source b.snapshot.libraries)

private inductive Test where
  | decision
  | protection
  | claim (c : Claim)
  deriving Inhabited

private def explain (root : Node) (fmt : Display) (m n : Program) (route : Route) (test : Test) (env : Assignment) : Check Change := do
  let (s,e) := witness m route env
  let old ← decideStep m s e
  let new ← decideStep n s e
  let whereAt := fmt.record s ++ " + " ++ fmt.record e
  let fields := stepProbe m n root s e ++ [("input",Diagnostic.inputJson m route env),
    ("before",Diagnostic.answerJson old),("after",Diagnostic.answerJson new)]
  match test with
  | .decision =>
    if old == new then throw "inconclusive: decision difference did not replay"
    return change "decision" (s!"{whereAt}: {fmt.answer old} -> {fmt.answer new}") fields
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
  let mut changes ← IO.ofExcept (limitChanges m n)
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
  let root ← IO.ofExcept before.snapshot.surface
  let next ← IO.ofExcept after.snapshot.surface
  let fmt := Diagnostic.display m root
  let mut warnings := #[]
  for a in m.routes do
    let .ok b := n.route a.state a.event | continue
    if !a.explicit || b.explicit then continue
    let l := (Review.stage root a a.rules.head! 0).2
    let k := (Review.stage next b b.rules.head! 0).2
    warnings := warnings.push (change "fallback"
      s!"{a.title}: explicit handler at L{l} now falls through to the process default at L{k}."
      [("state",toJson a.state),("event",toJson a.event),("beforeLine",toJson l),("afterLine",toJson k)])
  for p in root.all "policy" do
    let name := p.word 1
    let some q := (next.all "policy").find? (·.word 1 == name) | continue
    if wordsOf p != wordsOf q then
      changes := changes.push (change "policy" s!"Policy {name} changed (L{p.line} -> L{q.line})."
        [("name",toJson name),("beforeLine",toJson p.line),("afterLine",toJson q.line)])
  changes := warnings ++ (← contractChanges m n root fmt) ++ changes
  for (state,_) in m.states do
    let x := m.timers.lookup state
    let y := n.timers.lookup state
    if x != y then
      let showMs := fun d : Option Nat => (d.map fun k => s!"{k} ms").getD "none"
      let tick := min (x.getD (y.getD 0)) (y.getD (x.getD 0)) + 1
      let extra ← deadlineProbe m n root state tick
      changes := changes.push (change "deadline"
        s!"{state}: deadline {showMs x} -> {showMs y}. Expiry first differs at {tick} ms."
        ([("state",toJson state),("beforeMs",toJson x),("afterMs",toJson y),
          ("firstExpiryDifferenceMs",toJson tick)] ++ extra))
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
  let mut seeds := #[]
  for (route,test,_) in tests, f in findings do
    if f.sat then changes := changes.push (← IO.ofExcept (explain root fmt m n route test f.values))
    if f.sat && (test matches .decision) then seeds := seeds.push (witness m route f.values).2
  let changed := !seeds.isEmpty || !warnings.isEmpty
  let extended := changes.any (fun c => c.kind == "deadline" || c.kind == "reversible") ||
    (changed && (!traceable m || !traceable n))
  if !changes.isEmpty && Recorded.journaled m && Recorded.journaled n &&
      before.coverageIssues.isEmpty && after.coverageIssues.isEmpty then
    let a ← IO.ofExcept (Portable.prepare before.snapshot.source before.snapshot.libraries)
    let b ← IO.ofExcept (Portable.prepare after.snapshot.source after.snapshot.libraries)
    if let (.journal x j _,.journal y k _) := (a,b) then
      if Equivalence.Journals.check x.program y.program j k then return changes
    if let some trace := Receipts.compare a b then
      if trace.kind == "journal_trace" then changes := #[trace] ++ changes
      else changes := changes.push trace
  else if extended && !Recorded.journaled m && !Recorded.journaled n &&
      before.coverageIssues.isEmpty && after.coverageIssues.isEmpty then
    let a ← IO.ofExcept (Portable.prepare before.snapshot.source before.snapshot.libraries)
    let b ← IO.ofExcept (Portable.prepare after.snapshot.source after.snapshot.libraries)
    let extra := changes.toList.filterMap fun c =>
      (((c.details.getObjValD "probe").getObjValD "request").getObjVal? "event").toOption
    let trace ← IO.ofExcept (Execution.compare a b [0] extra)
    if trace.kind == "execution_trace" then changes := #[trace] ++ changes
    else changes := changes.push trace
  else if changed then
    let trace ← IO.ofExcept (workTrace m n root fmt (!warnings.isEmpty) seeds.toList)
    if trace.kind == "work_trace" then changes := #[trace] ++ changes
    else changes := changes.push trace
  return changes
end Fox.CLI.Diff
