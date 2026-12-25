import Fox.Check

open Fox

private def requireHistory (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def historyFails (src reason : String) : IO Unit := do
  try discard <| analyze src
  catch err =>
    requireHistory (err.toString.contains reason) s!"expected {reason}, got {err}"
    return
  throw (IO.userError ("accepted invalid history claim, expected " ++ reason))

private def checkInduction (src : String) (edits : Bool) : IO Report := do
  let r ← analyze src
  let policy ← IO.ofExcept (historyPolicy r.program [])
  requireHistory (policy.edits == edits && History.inductivePolicy r.program policy)
    "expected an inductive proof"
  requireHistory ((replayPaths r.program [] []).toOption.isNone)
    "accepted a history certificate without induction evidence"
  return r

def historyExtensionTests : IO Unit := do
  let stages := (List.range 20).map fun i => s!"Task{i}"
  let chain := (List.range 19).map fun i =>
    "in Task" ++ toString i ++ " { on S.Advance -> Task" ++ toString (i+1) ++ " }"
  let long ← analyze ("module Chain key K source S = Advance process P by K { state " ++
    String.intercalate " | " stages ++ " start S.Advance -> Task0 " ++ String.intercalate " " chain ++
    " otherwise reject Done } cover End { in Task19 on S.Advance }")
  requireHistory (long.reachability.warnings.isEmpty && long.paths > 16 && !long.covers.isEmpty)
    "lost deep witness in a stage-only process"
  let counter ← analyze "module Queue key File type Count = Int[0..85]
    source Desk = Open | Step | Close
    process P by File { state Work(n: Count) | Done
      start Desk.Open -> Work(n = 0)
      in Work(n) {
        on Desk.Step when n < 85 -> Work(n = n + 1) else -> reject Full
        on Desk.Close when n == 85 -> Done else -> reject Early
      }
      otherwise reject End }
    cover Last { in Work on Desk.Close yields commit to Done requests exactly [] }"
  requireHistory (!counter.covers.isEmpty && counter.paths > 64 && counter.reachability.warnings.isEmpty)
    "lost a deep witness with a linear counter"
  IO.FS.withTempDir fun dir => counter.write dir true
  historyFails "module Self key Case type N = Int[0..9]
    source S = Open | Tick | Finish
    process P by Case { state Wait(n: N) | Done
      start S.Open -> Wait(n = 0)
      in Wait(n) {
        on S.Tick -> Wait(n)
        on S.Finish when n > 0 -> Done else -> reject Early
      }
      otherwise reject Bad }
    cover Late { in Wait on S.Finish yields commit to Done requests exactly [] }"
    "unreachable cover Late"
  let growth := "module Growth key Case type N = Int[0..128]
    source S = Open(n: N) | Step | Finish
    process P by Case {
      state Wait(n: N) | Done
      start S.Open(n) {
        require n <= 1 else -> reject Bad
        -> Wait(n)
      }
      in Wait(n) {
        on S.Step when n <= 64 -> Wait(n = n + n) else -> reject Full
        on S.Finish when n == 65 -> Done else -> reject Early
      }
      otherwise reject Bad }
    cover Late { in Wait on S.Finish yields commit to Done requests exactly [] }"
  -- Starting at zero can repeat forever. Starting at one can never
  -- reach 65, but can double thirteen times to reach 8192.
  historyFails growth "unreachable cover Late"
  let high := growth.replace "128" "8192" |>.replace "<= 64" "<= 4096" |>.replace "== 65" "== 8192"
  let reached ← analyze high
  requireHistory (!reached.covers.isEmpty && reached.paths ≥ 15 && reached.reachability.warnings.isEmpty)
    "lost a symbolic doubling or failed to close the zero loop"
  IO.FS.withTempDir fun dir => reached.write dir true
  let conditional ← analyze (high.replace "n + n" "n + (if n == 0 then 1 else n)")
  requireHistory (!conditional.covers.isEmpty && conditional.paths ≥ 15) "lost a conditional counter"
  IO.FS.withTempDir fun dir => conditional.write dir true
  let large := (List.range 12).foldl (fun x _ => Expr.op "+" x x) (.var "counter")
  let path : History.Path := {state := ⟨"Wait",[("n",large)]⟩}
  requireHistory (path.excess.isSome && path.share.excess.isSome)
    "sharing hid a single oversized equation"
  let unchanged ← analyze (growth.replace "n + n" "n" |>.replace
    "S.Finish yields commit to Done" "S.Step yields commit to Wait")
  let warnings := String.intercalate "\n" unchanged.reachability.warnings
  requireHistory (!unchanged.covers.isEmpty && warnings.contains "unreachable from fresh, state Done" &&
    !warnings.contains "branch 1 of Wait / S.Step" && !unchanged.reachability.terminals.contains "Wait")
    "a symbolic self-loop must witness the branch without reopening the search"
  let finite := "module Fair key K type Amount = Int[3..5]
    source S = Begin | Confirm(n: Amount)
    sink Out = Paid(n: Amount)
    process P by K {
      state Waiting | Done
      start S.Begin -> Waiting
      in Waiting { on S.Confirm(n) { when n > 3 -> Done emit Out.Paid(n) else -> reject Small } }
      otherwise reject Bad }
    contract Once { per case at most 1 Out.Paid }
    progress Finish { from Waiting eventually Done assuming S.Confirm }"
  let confirmed ← analyze finite
  requireHistory (confirmed.paths == 3) "conditional payload did not enable the bounded path"
  historyFails (finite.replace "Begin |" "Begin(limit: Amount) |"
    |>.replace "state Waiting |" "state Waiting(limit: Amount) |"
    |>.replace "S.Begin -> Waiting" "S.Begin(limit) -> Waiting(limit)"
    |>.replace "in Waiting {" "in Waiting(limit) {"
    |>.replace "n > 3" "n > limit") "no certified continuation"

  let countdown ← IO.FS.readFile "examples/countdown.vow"
  let ranked ← checkInduction countdown false
  requireHistory (ranked.paths == 2) "the proof should not enumerate 100000 loop iterations"
  IO.FS.withTempDir fun dir => ranked.write dir true
  -- Isolate the termination check from the exact per-step contracts.
  let countdown := (countdown.splitOn "contracts complete").head!
  historyFails (countdown.replace "budget = budget - 1" "budget") "decreasing counter"
  historyFails (countdown.replace "Pause -> Running(budget)" "Pause -> Running(budget = 100000)")
    "decreasing counter"
  historyFails (countdown.replace "require n > 3" "require n > 3 and budget > 0"
    |>.replace "when budget > 0" "when budget > 1") "might disable Desk.Tick"
  historyFails (countdown ++ "undo { reversible in Running on Desk.Tick }") "inconclusive"

  -- The only common event can be interrupted by expiry in either tag.
  let timed := "module Swap key K source S = Open | Finish
    process P by K { state A | B | Done
      start S.Open -> A
      in A { on S.Finish -> Done after 1s -> B }
      in B { on S.Finish -> Done after 1s -> A }
      otherwise reject Bad }
    progress End { from A eventually Done assuming timers, S.Finish }"
  let swapped ← IO.ofExcept (Parser.parse timed >>= compile)
  requireHistory (!History.inductivePolicy swapped (← IO.ofExcept (historyPolicy swapped [])))
    "accepted interrupted event availability in a timed cycle"

  let reversible := "module Edit key K source S = Begin | Submit | Publish sink Out = Notice
    process P by K { state Draft | Review | Published
      start S.Begin -> Draft
      in Draft { on S.Submit -> Review on S.Publish -> Published emit Out.Notice }
      in Review { on S.Publish -> Published emit Out.Notice }
      otherwise reject Bad }
    undo { reversible in Draft on S.Submit }
    contract Once { per case at most 1 Out.Notice }
    progress Finish { from Draft eventually Published assuming S.Publish }
    cover Staged { in Review on S.Publish }"
  let edited ← checkInduction reversible true
  IO.FS.withTempDir fun dir => edited.write dir true
  historyFails (reversible.replace "at most 1" "at most 0") "inconclusive"
  let budget ← IO.FS.readFile "examples/budget.vow"
  discard <| checkInduction (budget ++ "
    contract Once { per case at most 1 Planning.Apply }
    progress Publish { from Draft eventually Published assuming Owner.Publish }") true
  let printing ← IO.FS.readFile "examples/printing.vow"
  discard <| checkInduction (printing ++ "
    progress Print { from Printing eventually Done assuming Press.Complete }") true
  IO.println "Conditional payloads, ranked cycles, reversible work limits and journal progress OK"
