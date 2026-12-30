import TestSupport.Proof

open Fox TestSupport

private def temporalTests : IO Unit := do
  let live := [-3,-7,-3]
  let payload := [-3,8,8,4,0]
  let reps := Flow.Key.represent [4] live payload
  expect (reps (-3) == Flow.Key.normalize live (-3) && reps 4 == 4 &&
    (payload.map reps).eraseDups.length == 4 && (payload.map reps).all (Flow.Key.pool [4] live payload.length).contains)
    "fresh key aliasing"
  expect (Flow.Clock.offsets (some []) [300001] == [0,300001]) "single timer sampling"
  expect (Flow.Clock.offsets none [2,3] == [0,1,2,3]) "relative timer sampling"
  for d in [1:10] do
    for p in [1:10] do
      for dt in [0:13] do
        let t := Flow.Clock.representative (some [p]) [d] dt
        expect (compare d (t+p) == compare d (dt+p) && decide (d ≤ dt) == decide (d ≤ t))
          "sampling changed the relative expiry or tie with a newly armed clock"
  let ds := [("n",Domain.number 1 3),("ref",.key),("same",.key),("prior",.key),("fixed",.key)]
  let args := [3,987654321,987654321,-1,42]
  let compressed := Flow.Payload.canonical [42] [-1] ds args
  expect (compressed == [3,-2,-2,-1,42]) "numeric argument, fresh key, prior key or constant changed"
  expect (Flow.Payload.valid (Flow.Key.pool [42] [-1] ds.length).contains ds compressed)
    "payload escaped the finite domain"
  expect (!Flow.Payload.valid (fun _ => true) ds [0,1,1,2,3] &&
    !Flow.Payload.valid (fun _ => true) ds [1,2,3,4]) "bad numeric value or arity admitted"
  let keys := (List.range 5).map fun i => (toString i,Domain.key)
  let patterns := Flow.Payload.rows [] [] [] keys
  expect (patterns.length == 52 && patterns.eraseDups.length == 52) "five-key equality patterns"
  -- Exhaust all 5^5 ways to assign five concrete names to the five slots.
  let assignments := keys.foldl (fun rows _ =>
    rows.flatMap (fun xs => ([10,20,30,40,50] : List Int).map (· :: xs))) [[]]
  for raw in assignments do
    let sample := Flow.Payload.canonical [] [] keys raw
    expect (patterns.contains sample && sample.eraseDups.length == raw.eraseDups.length)
      "lost equality pattern in canonical input"
  expect (Flow.Payload.canonical [42] [-1] ds compressed == compressed)
    "canonical assignment changed on a second pass"
  let loop : CTL.Graph := [[0,1],[]]
  let untilExit := fun b => CTL.Formula.untilOp b (.atom [0]) (.atom [1])
  expect (CTL.check [(loop,[untilExit false])]) "exit should be possible"
  expect (!CTL.check [(loop,[untilExit true])]) "an infinite loop escaped strong until"
  expect (CTL.check [([[]],[.next true (.atom [0]),.next false (.atom [0])])]) "sink lost stuttering"
  expect (!CTL.check [([],[])]) "empty graph"
  expect (!CTL.check [([[1]],[])]) "dangling edge"
  let chain : Graph.Step Nat := fun n => .ok (if n < 2 then [n+1] else [])
  let check := Graph.check 0 chain [0,1,2]
  expect (check [[1],[2],[]]) "complete chain rejected"
  expect (!check [[1],[],[]]) "missing successor"
  expect (!check [[1],[2],[2]]) "invented batch at sink"
  let branch := fun (xs : List Nat) => Graph.check 0
    (fun n => .ok (if n == 0 then xs else [])) [0,1,2,3]
  for js in [[1,2,3],[3,2,1],[2,1,3],[1,1,2,3]] do
    expect (branch [1,2,3] [js,[],[],[]]) "changed successor set under reordering"
  expect (branch [1,2,1,3] [[3,2,1],[],[],[]]) "duplicate results changed the graph"
  expect (!branch [1,2,3] [[2,2,1],[],[],[]]) "duplicate hid a missing result"
  expect (!branch [1,2,3] [[3,2,1,4],[],[],[]]) "out-of-range destination was discarded"
  expect (!branch [1,2,3] [[3,2,1],[],[]]) "missing row was hidden by zip"
  expect (!branch [1,2,3] [[3,2,1],[],[],[],[]]) "extra row was hidden by zip"
  expect (!Graph.check 0 chain [0,1] [[1],[]]) "truncated graph"
  expect (!Graph.check 0 chain [0,1,2,3] [[1],[2],[],[]]) "unreachable extra node"
  IO.println "Strong until, sink semantics and exact graph checks OK"

private def batchTests : IO Unit := IO.FS.withTempDir fun dir => do
  let timed := "module Watch key K source S = Begin | Chain sink Out = Chain | Notice
    process P by K {
      state Waiting | Done
      start S.Begin -> Waiting emit Out.Chain
      start S.Chain -> Waiting
      in Waiting { after 1ms -> Done }
      otherwise reject Bad }"
  let pair := "flow Pair {
    use Watch as Left finish Done
    use Watch as Right finish Done
    link Left.Out.Chain -> Right.S.Chain
    accept Left.S.Begin
    check AX(Left.Waiting and Right.Waiting)
    check AX(AX(Left.Done and Right.Waiting))
    check AF(finished) }"
  let run := fun s => discard (Flow.analyze dir s)
  let write := IO.FS.writeFile (dir / "watch.fox")
  -- Two timers start together. An ordinary message cannot commit while
  -- either is waiting. The old millisecond enumeration exceeded 2,048.
  write (timed.replace "1ms" "5min")
  let timers ← Flow.analyze dir pair
  expect (timers.graphs.head!.nodes.size == 4) "shared expiry produced extra ages"
  timers.write dir true
  let waiting := timers.graphs.head!.nodes[1]![0]!
  for delay in [0,300000,300001,1000000000] do
    let full := Flow.Host.advance timers.model waiting delay
    let sampled := Flow.Host.atDelay timers.model waiting delay
    let raw := Flow.firstDue timers.model full
    expect (raw == Flow.firstDue timers.model sampled &&
      raw == (if delay ≤ 300000 then none else some "Left")) "priority or expiry threshold changed"
  fails "failed 1 case" (run (pair.replace "Left.Done and Right.Waiting" "Left.Waiting and Right.Done"))
  write (timed.replace "1ms" "5min" |>.replace "in Waiting {" "in Waiting { on S.Begin -> Waiting")
  fails "failed 1 case" (run pair)
  write (timed.replace "Waiting emit Out.Chain" "Waiting"
    |>.replace "after 1ms -> Done" "after 5min -> Done emit Out.Chain")
  run (pair.replace "check AX(Left.Waiting and Right.Waiting)" "")
  write (timed.replace "1ms -> Done" "1ms -> Done emit Out.Notice")
  fails "overdue participant Right" (run (pair.replace "accept Left.S.Begin"
    "link Left.Out.Notice -> Right.S.Chain accept Left.S.Begin"))
  write (timed.replace "Waiting | Done" "Waiting | Holding | Done"
    |>.replace "1ms -> Done }" "1ms -> Holding } in Holding { after 1ms -> Done }")
  fails "capacity blocks expiry" (run (pair.replace "accept Left.S.Begin"
    "capacity Seat 1 when Left.Holding | Right.Holding accept Left.S.Begin"))
  write (timed.replace "after 1ms -> Done" "on S.Chain -> Waiting emit Out.Chain")
  fails "infinite internal cascade" (run "flow Loop { use Watch as A finish Done
    link A.Out.Chain -> A.S.Chain accept A.S.Begin }")
  let self := "flow Loop { use Watch as A finish Done accept A.S.Begin accept A.S.Chain
    check EG(not finished) check AG(not deadlock) }"
  run self
  fails "failed 1 case" (run (self.replace "EG(not finished)" "AF(finished)"))
  let typed := timed.replace "Chain sink" "Chain(x: K) sink"
    |>.replace "Out = Chain" "Out = Chain(x: K)"
    |>.replace "S.Begin -> Waiting emit Out.Chain" "S.Begin -> Waiting"
  write typed
  IO.FS.writeFile (dir / "other.fox") (typed.replace "module Watch" "module Other")
  fails "nominal types" (run (pair.replace "Watch as Right" "Other as Right"))
  write (typed.replace "key K" "type T = Int[0..5000] key K" |>.replace "x: K" "x: T")
  -- Neither accepted port can commit from Waiting. The timer must fire
  -- even when the ignored input ranges over 5,001 different values.
  fails "failed 1 case assertion EG" (run self)
  let forced ← Flow.analyze dir (self.replace "EG(not finished)" "AF(finished)")
  expect (forced.numeric.isSome && forced.graphs.head!.nodes.size == 3) "missed forced expiry"
  IO.FS.writeFile (dir / "Forced.lean") forced.certificate
  kernelCheck (dir / "Forced.lean")
  write (typed.replace "key K" "type T = Int[0..5000] key K" |>.replace "x: K" "x: T, y: T")
  fails "at most one key and one bounded number" (run self)
  write "module Watch key K type Count = Int[1..3]
    source S = Begin(n: Count, keyId: K)
    process P by K {
      state Waiting(n: Count) | Done
      start S.Begin(n) -> Waiting(n)
      in Waiting(n) { after 5min -> Done }
      otherwise reject Bad }"
  let offered := "flow Wait {
    use Watch as Service finish Done
    offer Service.S.Begin(n = 2, keyId = \"t-5\")
    check AX(Service.Waiting) check AF(finished) }"
  let sample ← Flow.analyze dir offered
  let active := sample.graphs.head!.nodes[1]![0]!
  for ms in [299999,300000,300001,1000000000] do
    let expected := if ms ≤ 300000 then none else some "Service"
    let raw := Flow.Host.advance sample.model active ms
    let reduced := Flow.Host.atDelay sample.model active ms
    expect (Flow.firstDue sample.model raw == expected && Flow.firstDue sample.model reduced == expected)
      s!"five-minute timer chose the wrong action at {ms} ms"
  sample.write dir true
  let openInput ← Flow.analyze dir (offered.replace "offer Service.S.Begin(n = 2, keyId = \"t-5\")"
    "accept Service.S.Begin")
  expect (openInput.graphs.head!.nodes.size == 5) "accepted numeric range was not explored"
  openInput.write dir true
  fails "out of domain" (run (offered.replace "n = 2" "n = 4"))
  -- A finished role must not consume the attempt budget while its peer
  -- is still open. The host can still receive and refuse its inputs.
  let saved := "module Watch key K type Amount = Int[1..316]
    source S = Begin(n: Amount)
    process P by K { state Done(n: Amount)
      start S.Begin(n) -> Done(n)
      otherwise reject Bad }"
  let independent := "flow Pair {
    use Watch as Left finish Done
    use Watch as Right finish Done
    accept Left.S.Begin
    offer Right.S.Begin(n = 1)
    check AF(finished) }"
  write saved
  let wide ← Flow.analyze dir independent
  let nodes := wide.graphs.head!.nodes
  expect (nodes.size == 634) "lost states while skipping refused inputs"
  let some active := nodes.find? (fun pop =>
      (pop[0]!.lookup "Left").get!.state.tag == "Done" &&
      (pop[0]!.lookup "Right").get!.state.tag == "fresh")
    | throw <| IO.userError "missing active peer"
  let (count,next) ← IO.ofExcept (Flow.outgoing wide.model active)
  expect (count == 1 && next.length == 1) "explored refused inputs on finished role"
  let some refused := (Flow.Host.available wide.model active).find? (·.input.1 == "Left")
    | throw <| IO.userError "lost permitted refusal"
  expect ((← IO.ofExcept (Flow.Host.dispatch wide.model active refused)).isNone) "accepted closed input"
  write (saved.replace "316" "3")
  let small ← Flow.analyze dir independent
  small.write dir true
  let team := "flow Team { use Watch as Members finish Saved
    accept Members.S.Add check AF(finished) }"
  let group := fun (names : List String) =>
    let fields := String.intercalate ", " (names.map (· ++ ": K"))
    let args := String.intercalate ", " names
    "module Watch key K source S = Add(" ++ fields ++ ") process Group by K {
      state Saved(" ++ fields ++ ") start S.Add(" ++ args ++ ") -> Saved(" ++ args ++ ")
      otherwise reject Closed }"
  write (group ["a","b","c","d","e"])
  let five ← Flow.analyze dir team
  expect (five.graphs.head!.nodes.size == 53) "missing a five-key population"
  five.write dir true
  write (group ["a","b","c","d","e","f","g","h"])
  fails "4140 (limit 2048)" (run team)
  IO.println "Timer ties, forced delivery, blocked expiry, infinite cascades and budgets OK"

def main : IO Unit := do
  batchTests
  temporalTests
