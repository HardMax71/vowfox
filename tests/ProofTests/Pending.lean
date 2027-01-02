import Fox.Migration.Pending
import Fox.Equivalence.Admission

open Fox Fox.Flow Fox.Portable.Linked Fox.Equivalence.Pending

#print axioms completion

private def tied (period : String) : IO Flow.Model := do
  let flow ← IO.FS.readFile "runtime/tests/tied/flow.fox"
  let start ← IO.FS.readFile "runtime/tests/tied/start.fox"
  let child ← IO.FS.readFile "docs/examples/handoff.fox"
  let sources := [flow,start,child.replace "5min" period]
  let (m,_) ← IO.ofExcept (sources.mapM Parser.parse >>= bindTrees)
  return m

def main : IO Unit := do
  let a ← tied "5min"
  let b ← tied "4min"
  let openJob : Input := ⟨0,0,"Start",⟨"Desk.Open",[]⟩⟩
  let before ← IO.ofExcept (accept a (initial a 1) openJob)
  let root ← IO.ofExcept (accept a before {wake (0,"A") with delay := 300001})
  let last ← IO.ofExcept (accept a root (wake (0,"B")))
  let g := (graph a b 1).rooted root
  unless g.check [last,root] do throw <| IO.userError "overdue agreement lost"
  -- Two children expire at the same time. A capacity held by A can
  -- make the only legal wake of B impossible in both editions.
  let limited (m : Flow.Model) := {m with capacities := [("Agent",1,[("A","Queued"),("B","Queued")])]}
  for m in [limited a,limited b] do
    let .error "capacity blocks expiry" := submit m root (wake (0,"B"))
      | throw (IO.userError "expected capacity to block the second wake")
  if ((graph (limited a) (limited b) 1).rooted root).check [root,last] then
    throw (IO.userError "equal errors cannot establish completion")
  let wrong := wake (0,"A")
  let (.error _,stuck) := attempt a root wrong | throw (IO.userError "wrong wake accepted")
  unless stuck == root && pending a stuck == some (0,"B") && !settled a stuck do
    throw (IO.userError "wrong wake must leave B waiting indefinitely")
  let other : Input := {openJob with index := 1}
  unless Equivalence.Composition.together a (initial a 2) openJob other do
    throw (IO.userError "independent timed starts rejected")
  for bad in [[root],[last],[root,root],[root,before,last]] do
    if g.check bad then throw <| IO.userError "unchecked edge or clock accepted"
  if ((graph a b 1).rooted before).check [before,root,last] then
    throw <| IO.userError "different on-time delays accepted"
  let later ← tied "6min"
  if ((graph a later 1).rooted root).check [root,last] then
    throw <| IO.userError "lost mandatory wake"
  let attempts := [openJob,wake (0,"A"),{wake (0,"B") with delay := 1},wake (0,"B"),
    {openJob with delay := 10^30}]
  let (answers,done) := turns (attempt b) root attempts
  unless done = last do throw <| IO.userError "terminal state changed"
  let [.error _,.error _,.error _,.ok commit,.ok blocked] := answers
    | throw <| IO.userError "late wake or stray request affected the queue"
  unless commit.committed && !blocked.committed && blocked.finished do
    throw <| IO.userError "expected one commit followed by a blocked decision"
  IO.println "A closed wake sequence covers retries, all clock readings and a blocked terminal call."
