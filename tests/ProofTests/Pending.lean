import Fox.Migration.Pending

open Fox Fox.Flow Fox.Portable.Linked Fox.Equivalence.Pending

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
