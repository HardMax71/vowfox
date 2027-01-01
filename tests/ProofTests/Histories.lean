import TestSupport.History
import TestSupport.Proof

open Fox TestSupport

private def historyTests : IO Unit := do
  let src := "module Fair key K type Amount = Int[3..5]
    source S = Begin | Confirm(n: Amount)
    sink Out = Paid(n: Amount)
    process P by K {
      state Waiting | Done
      start S.Begin -> Waiting
      in Waiting { on S.Confirm(n) -> Done emit Out.Paid(n) }
      otherwise reject Bad }
    contract Once { per case at most 1 Out.Paid }
    progress Finish { from Waiting eventually Done assuming S.Confirm }"
  let r ← analyze src
  let pol ← IO.ofExcept (historyPolicy r.program [])
  let failed := fun rounds msg => do
    let qs := History.generate r.program pol rounds
    let fs ← solve qs.toArray
    fails msg (validate fs)
  let step : History.Round := ⟨[true],[]⟩
  let done : History.Round := ⟨[],[]⟩
  failed [] "missing witness"
  failed [step] "missing witness"
  failed [step,step] "unexplored frontier"
  failed [step,done] "incomplete path evidence"
  failed [step,⟨[false],[]⟩] "reachable step"
  failed [step,step,⟨[],[true]⟩] "incomplete path evidence"
  -- A valid continuation has to choose an in-range payload, even when
  -- the tape has no value (and would otherwise default to zero).
  IO.FS.withTempDir fun dir => r.write dir true
  let finite := src.replace "-> Done emit Out.Paid(n)"
    "{ when n > 3 -> Done emit Out.Paid(n) else -> reject Small }"
  let confirmed ← analyze finite
  expect (confirmed.paths == 3) "conditional payload did not enable the bounded path"
  fails "no certified continuation" (discard <| analyze (finite.replace "Begin |" "Begin(limit: Amount) |"
    |>.replace "state Waiting |" "state Waiting(limit: Amount) |"
    |>.replace "S.Begin -> Waiting" "S.Begin(limit) -> Waiting(limit)"
    |>.replace "in Waiting {" "in Waiting(limit) {"
    |>.replace "n > 3" "n > limit"))

  let loop := "module Cycle key K source S = Begin | Tick
    process P by K { state Running
      start S.Begin -> Running
      in Running { on S.Tick -> Running }
      otherwise reject Bad }
    cover Loops { in Running on S.Tick }"
  let cycle ← analyze loop
  IO.FS.withTempDir fun dir => cycle.write dir true
  discard <| analyze (loop ++ "
    progress Active { from Running eventually Running }")
  let beat ← read "heartbeat"
  let hb ← analyze beat
  let policy ← IO.ofExcept (historyPolicy hb.program [])
  expect (History.inductivePolicy hb.program policy && hb.paths == 2) "did not prove the unbounded loop"
  -- Mutate only the policy under test, keeping per-step checks out of the way.
  let beat := (beat.splitOn "contracts complete").head!
  mutate beat "Desk.Tick -> Waiting" "Desk.Tick -> Waiting emit Outbox.Notify" "OneNotice"
  mutate beat "assuming Desk.Finish" "" "indefinite silence"
  mutate beat "assuming Desk.Finish" "assuming Desk.Tick" "symbolic path budget"
  let timer := beat.replace "assuming Desk.Finish" "assuming timers"
    |>.replace "on Desk.Finish -> Closed" "after 5min -> Closed"
    |>.replace " | Finish" ""
  let t ← analyze timer
  expect (t.paths == 2) "timer driver failed on a self loop"
  let poll ← read "polling"
  let recurring ← analyze poll
  let pol ← IO.ofExcept (historyPolicy recurring.program [])
  expect (History.inductivePolicy recurring.program pol) "multi-state fair response"
  -- An intermittent Finish can be postponed forever by alternating Tick.
  let inconsistent := poll.replace "on Desk.Tick -> Waiting
    on Desk.Finish -> Ready"
    "on Desk.Tick -> Waiting"
  let alt ← IO.ofExcept (Parser.parse inconsistent >>= compile)
  expect (!History.inductivePolicy alt pol) "accepted intermittently enabled driver"
  let broken := History.certifiedQueries hb.program policy {}
  let fs ← solve broken.toArray
  fails "missing witness" (validate fs)

  IO.println "History replay rejects truncated searches, wrong arity and false pruning"

def main : IO Unit := do
  historyTests
  attemptTests
