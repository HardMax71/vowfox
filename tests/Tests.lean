import Std.Async.Basic
import Fox.Flow.Review
import Fox.Timed
import ReviewTests
import ExtensionTests
import ApplicationTests
import HistoryTests
import FieldTests
import ClockZones

open Fox

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

private def syntaxTests : IO Unit := do
  expect (String.intercalate "\n" Parser.grammarLines ++ "\n" ++ Parser.Grammar.lexer ++ "\n" ==
    (← IO.FS.readFile "Fox/Syntax/Fox.g4")) "compiled grammar does not match Fox.g4"
  for text in ["","module Shop.Orders","Київ","fox 🦊"] do
    expect (Parser.Grammar.chars text == text.toList) "grammar character decoding"
  for s in Parser.literals ++ ["","moduleX","Module","крок","🦊"] do
    expect (Parser.isLiteral s == Parser.literals.contains s) s!"literal lookup for {s}"
  let production := fun s => Parser.Grammar.compile ["grammar Fox;",s]
  let body := "p: ('(' ID ')' | '|' NAME?)+ ';' ;"
  let some (rs,_) := production body | throw (IO.userError "quoted punctuation")
  expect (decide (Parser.Grammar.renderRules rs =
    Parser.Grammar.bodyTokens ["grammar Fox;",body])) "lost grouping"
  for bad in ["p: (ID;", "p: ID);", "p: ID+?;", "p: | ID;", "p: ID | ;",
      "p: ID; p: NAME;", "p: ';", "p: NAME", "p: ID* +;"] do
    expect (production bad).isNone s!"invalid grammar accepted {bad}"
  expect ((Parser.Grammar.render (.many (.alt (.sym "ID") (.sym "NAME"))) 0).isNone)
    "unparenthesized choice under repetition"
  let mut sources := 0
  for file in ← System.FilePath.walkDir "docs/examples" do
    if file.extension == some "fox" then
      let src ← IO.FS.readFile file
      let tree ← IO.ofExcept (Parser.parse src)
      expect (Parser.accepts (src.splitOn "\n") tree) s!"invalid derivation for {file}"
      sources := sources + 1
  let mixed ← IO.FS.readFile "tests/codegen/names.fox"
  let names ← IO.ofExcept (Parser.parse mixed)
  expect (Parser.accepts (mixed.splitOn "\n") names) "snake case derivation"
  expect (!Parser.accepts ((mixed.replace "order_id" "orderId").splitOn "\n") names) "altered identifier"
  expect ((Parser.parse (mixed.replace "order_id" "_id")).toOption.isNone) "invalid leading underscore"
  let src := "module M key K source S = E process P by K { state A start S.E -> A otherwise reject R } "
  let tree ← IO.ofExcept (Parser.parse src)
  let lib := "library L key K"
  let library ← IO.ofExcept (Parser.parse lib)
  let files := [[src],["// Київ",lib]]
  let trees := [tree,← IO.ofExcept (Parser.parse ("// Київ\n" ++ lib))]
  expect (Parser.acceptsFiles files trees) "valid source and library"
  expect (!Parser.acceptsFiles files [tree,library]) "ignored shifted library line"
  expect (!Parser.acceptsFiles files trees.reverse) "swapped parse trees"
  expect (!Parser.acceptsFiles files [tree]) "dropped the last file"
  expect (!Parser.acceptsFiles [[src]] trees) "ignored an extra parse tree"
  expect (!Parser.acceptsFiles [[src ++ "\n"]] [tree]) "embedded line break"
  expect (!Parser.accepts [src ++ " extra"] tree) "unconsumed token"
  expect (!Parser.accepts [src.replace "module M" "moduleM"] tree) "split identifier"
  expect (!Parser.accepts [src.replace "A otherwise" "B otherwise"] tree) "changed state"
  expect (!Parser.accepts [src] (.mk "library" tree.line tree.parts)) "false grammar production"
  expect (!Parser.accepts [src] (.mk tree.kind 2 tree.parts)) "incorrect line"
  let cr := "// note\r" ++ src
  expect (Parser.accepts [cr] (← IO.ofExcept (Parser.parse cr))) "carriage return swallowed declaration"
  let timed := fun (rule : String) => src.replace "otherwise" ("in A { " ++ rule ++ " } otherwise")
  for unit in ["ms","s","min","h","d"] do
    let s := timed s!"after 1{unit} -> A"
    expect (Parser.accepts [s] (← IO.ofExcept (Parser.parse s))) s!"timer in {unit}"
  let errors := ["format 9 " ++ src, src.replace "module M" "module M 9", src ++ "expect T { S.E -> A }",
    src ++ "contract C { in fresh on S.E must commit A }", src.replace "-> A" "-> reject R emit T.X",
    src.replace "otherwise reject R" "", src ++ "$", src ++ "module M",
    timed "after 5 -> A", timed "after 0.5min -> A", timed "after 5days -> A",
    timed "after 5min -> reject R", src ++ "contract C { in fresh after 5s must reject R }",
    src ++ "example T { wake -> idle }", src ++ "example T { S.E -> idle }",
    src ++ "contracts complete otherwise commit A", src ++ "contract C { per case at most 1 A }",
    src ++ "exchange C { send T.X pending A receive S.E }",
    src ++ "progress C { from A eventually A assuming }"]
  for s in errors do expect (Parser.parse s).toOption.isNone s!"unexpected parse: {s}"
  IO.println s!"Syntax OK, {sources} files, {errors.length} rejected inputs"

private def fails (message : String) (trial : IO Unit) : IO Unit := do
  try trial
  catch err =>
    expect (err.toString.contains message) s!"expected {message}, got {err}"
    return
  throw <| IO.userError s!"missed defect: {message}"

private def mutate (src old newPart message : String) : IO Unit := do
  let head :: tail := src.splitOn old | throw <| IO.userError "empty input"
  expect (!tail.isEmpty) s!"stale test for {old}"
  let changed := head ++ newPart ++ String.intercalate old tail
  fails message (discard <| analyze changed)

private def read (s : String) := IO.FS.readFile ("docs/examples/" ++ s ++ ".fox")

-- Keep every successful query from the original, but change the normalized
-- handler independently. The proof of Local must fail on the actual model.
private def disagree (r : Report) : IO Unit := do
  let edited := (← read "refund").replace "when amount < limit"
    "when amount < limit or amount == 37001"
  let bad ← IO.ofExcept (Parser.parse edited >>= compile)
  let source := Proof.generate r.snapshot bad r.findings
  IO.FS.withTempDir fun dir => do
    let path := dir / "WrongModel.lean"
    IO.FS.writeFile path source
    fails "omega could not prove" (kernelCheck path)
  IO.println "Lean rejected the altered handler despite intact solver evidence"

private def certificateTests : IO Unit := do
  let src := "module Test key Case type Amount = Int[0..2] source S = Open(x: Amount)
    process P by Case { state A | B
      start S.Open(x) { when x == 3 -> A else -> B } otherwise reject Bad }"
  let snapshot : Snapshot := ⟨src,[]⟩
  let m ← IO.ofExcept snapshot.compile
  let checks ← solve (obligations m)
  let [dead] := (checks.filter (!·.matches)).toList
    | throw <| IO.userError "expected one failed feasibility check"
  expect (dead.query.label.contains "feasible branch") "wrong failed obligation"
  IO.FS.withTempDir fun dir => do
    let path := dir / "Reduced.lean"
    let reject := fun (fs : Array Finding) (why : String) => do
      IO.FS.writeFile path (Proof.generate snapshot m fs)
      fails why (kernelCheck path)
    let good := checks.filter Finding.matches
    reject good "incomplete local evidence"
    reject (checks.map (fun f => if f.matches then f else good[0]!)) "type mismatch"
    -- Same label and polarity, but a tautology in place of the dead guard.
    let forged := {dead with query := {dead.query with formula := Expr.yes}, sat := true}
    reject (checks.map (fun f => if f.matches then f else forged)) "type mismatch"
    let r ← analyze (← read "credit")
    let truncated := r.findings.pop
    IO.FS.writeFile path (Proof.generate r.snapshot r.program truncated)
    fails "incomplete path evidence" (kernelCheck path)
  IO.println "Lean rejected omitted, duplicated, substituted and truncated evidence"

private def mutations : IO Unit := do
  let support ← read "support"
  let retry ← read "retry"
  let refund ← read "refund"
  let budget ← read "budget"
  mutate support "after 5min" "after 6min" "timer mismatch"
  mutate support "after 5min" "after 0s" "invalid timer"
  mutate support "after 5min" "after 1h -> ReplyRequested after 5min" "duplicate"
  mutate support "at 301s Agent" "at 5min Agent" "expiry observation"
  mutate support "at 300002ms" "at 1s" "time went backwards"
  mutate support "assuming timers, Human.Answered" "assuming timers" "indefinite silence in WaitingForHuman"
  mutate support "assuming timers" "" "indefinite silence in WaitingForAI"
  mutate refund "on Inspector.Passed {" "on Manager.Approve -> Requested emit Refunds.Pay(amount) on Inspector.Passed {" "contract fallback"
  mutate refund "state.amount >= state.limit" "state.amount > state.limit" "contract gap"
  mutate refund "requests exactly [Refunds.Pay(amount = state.amount)]" "requests any" "contract gap"
  mutate refund "amount < limit" "amount < limit or amount == 37001" "state_amount=37001"
  mutate refund "else -> Review" "when amount > limit -> Review" "guard gap"
  mutate refund "else -> Review" "when amount <= limit -> Review" "guard overlap"
  mutate refund "amount < limit" "amount < 1" "feasible branch"
  mutate refund "state.amount >= state.limit" "state.amount > 50000" "applicable RequireReview"
  mutate retry "after 10s" "after 11s" "timer mismatch"
  mutate retry "attempt + 1" "attempt" "contract RetryFailure"
  let monitors := (retry.splitOn "contracts complete").head!
  mutate monitors "matching ticket, attempt" "matching ticket" "exchange DraftAttempt"
  mutate monitors "attempt + 1" "attempt" "reused attempt"
  mutate monitors "-> Withdrawn\n" "-> Withdrawn emit AI.Cancel(ticket, attempt = upcoming)\n" "exchange DraftAttempt"
  mutate monitors "emit Outbox.Reply(ticket, answer)" "emit Outbox.Reply(ticket, answer) emit Outbox.Reply(ticket, answer)" "SingleReply"
  mutate budget "used = 0" "used = 2" "invariant WithinLimit"
  mutate budget "limit > 0 else" "limit > 1000 else" "opening commit"
  mutate budget "used = used + event.units)" "used = used + event.units) emit Planning.Apply(units = used)" "reversible work"
  mutate budget "used = used + event.units)" "used = used + event.units + 1)" "output range"
  mutate budget "always state.limit > 0" "always state.limit < 0" "inhabited Draft"
  mutate budget "used = 30)" "used = 31)" "example mismatch"
  mutate (← read "credit") "emit Payments.Transfer(account, amount)"
    "emit Payments.Transfer(account, amount = 1200)" "contract PayApprovedAmount"
  mutate (← read "manufacturing") "matching drawing, revision" "matching revision" "RejectMismatches"
  let hidden := "module Test key K type T = Int[1..3] source S = Open(x: T) | Finish
    process P by K { state A(x: T) | B start S.Open(x) -> A(x)
      in A { on S.Finish -> B } otherwise reject Bad }
    contract Typed { in A on S.Finish when state.x == 3 must commit B requests exactly [] }
    cover Reach { in A on S.Finish when state.x == 3 }"
  discard <| analyze hidden
  mutate hidden "-> A(x)" "-> A(x = 1)" "unreachable cover"
  expect (replayModel ⟨"bogus", .op ">" (.var "x") (.num 5), true⟩ ["x","2"]).toOption.isNone "forged SAT witness"
  IO.println "Mutations and witness rejection OK"

private def extensions : IO Unit := do
  let printing ← read "printing"
  let good ← IO.ofExcept (Parser.parse printing)
  let changed ← IO.ofExcept (Parser.parse (printing.replace "left = 7)" "left = 10)"))
  expect (Source.journalCheck [good] && !Source.journalCheck [changed])
    "journal certificate missed an altered balance"
  let (m,j) ← IO.ofExcept (Source.journalPlan [good])
  let posted ← IO.ofExcept (Journal.replay m j (Source.histories m).head!)
  expect (posted.accepted.length == 6) "duplicate consumed a revision"
  let (answer,after) ← IO.ofExcept
    (Journal.submit m j posted "\"void\"" 4 (.adjust "reverse" "Press" "\"b\"" 0))
  expect (answer == .reject "Duplicate" && after.accepted == posted.accepted &&
    after.state == posted.state && after.credits == posted.credits) "retry changed a closed book"
  let delivery ← read "delivery"
  mutate (← read "credit") "matching account, amount" "matching account" "commitment Reimburse"
  mutate delivery "occurred <= due" "occurred < due" "commitment Deliver"
  mutate delivery "event.now > due" "event.now >= due" "commitment Deliver"
  mutate delivery "Escalated(due) emit" "Escalated(due = event.now) emit" "commitment Deliver"
  mutate delivery "-> Refunded(due)" "-> Refunding(due)" "commitment Deliver"
  mutate printing "event.left < left" "event.left <= left" "commitment Produce"
  mutate printing "correct by Press" "correct by Desk" "example mismatch"
  mutate printing "left = 7)" "left = 10)" "example mismatch"
  mutate printing "reject ConflictingId" "reject StaleRevision" "example mismatch"
  mutate printing "always state.left <= state.total"
    "always state.left <= state.total and state.left <= 99999" "journal Produce"
  mutate printing "journal Produce" "journal Other" "unknown journal"
  mutate printing "amend by Desk" "amend by Fiction" "unknown authority"
  let noBook := (printing.splitOn "journal Produce").head!
  fails "commitment Produce" (discard <| analyze (noBook ++ "undo { reversible in Printing on Press.Count }"))
  let edit := noBook.replace "source Desk = Start" "source Desk = Refresh | Start"
    |>.replace "on Press.Count {" "on Desk.Refresh -> Printing(total, left) on Press.Count {"
  discard <| analyze (edit ++ "undo { reversible in Printing on Desk.Refresh }")
  let timed := "module Timed key K source Desk = Begin | Leave
    process P by K { state Waiting | Done start Desk.Begin -> Waiting
      in Waiting { on Desk.Leave -> Done after 5min -> Done } otherwise reject Bad }
    undo { reversible in Waiting on Desk.Leave }"
  fails "reversible timer change" (discard <| analyze timed)
  IO.println "Commitment, deadline, compensation and journal mutations OK"

private def dayTimer : IO Unit := do
  let handoff := (← read "handoff").replace "after 5min ->" "after 1d ->"
  fails "timer mismatch" (discard <| analyze (handoff.replace "after 5min" "after 23h"))
  let r ← analyze (handoff.replace "after 5min" "after 24h")
  IO.FS.withTempDir fun dir => r.write dir true
  IO.println "Lean accepted a day as 24 hours"

-- Changing an unconstrained destination preserves every written contract.
-- The two separate programs each check, but their pairing must fail.
private def mistranslation : IO Unit := do
  let src := "module Free key K source S = Begin process P by K {
    state Done | Lost start S.Begin -> Done otherwise reject Bad }"
  let r ← analyze src
  let bad ← analyze (src.replace "-> Done" "-> Lost")
  IO.FS.withTempDir fun dir => do
    r.write dir true
    let path := dir / "Mismatched.lean"
    IO.FS.writeFile path (Proof.generate r.snapshot bad.program r.findings)
    fails "unsolved goals" (kernelCheck path)
  IO.println "Lean rejected an unconstrained change to a source decision"
  let ordered ← analyze "module Gates key K type T = Int[0..9]
    source S = Begin(ref: K, x: T) | Step(ref: K, y: T)
    process P by K {
      fixed ref: K
      state Started(x: T) | A | B | C
      start S.Begin(ref, x) -> Started(x)
      in Started(x) {
        on S.Step(y) {
          matching ref else -> reject Wrong
          require y > 0 else -> reject Small
          when x > 0 implies y == 1 -> A
          when x > 0 and y == 2 -> B
          else -> C
        }
      }
      otherwise reject Bad
    }
    contract Good {
      in Started on S.Step
      when state.ref == event.ref and event.y > 0 and (state.x > 0 implies event.y == 1)
      must commit A requests exactly []
    }"
  IO.FS.withTempDir fun dir => ordered.write dir true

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
  discard <| analyze (src.replace "-> Done emit Out.Paid(n)"
    "{ when n > 3 -> Done emit Out.Paid(n) else -> reject Small }")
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

private def flowHistoryTests : IO Unit := IO.FS.withTempDir fun dir => do
  let check := fun src => Flow.analyze "docs/examples" src
  let run := fun src => discard (check src)
  let reservations ← read "reservations"
  let budget ← check reservations
  fails "failed 1 case" (run (reservations.replace "accept Plan.undo" ""))
  fails "no journal" (run (reservations.replace "Plan.undo" "Plan.reverse"))
  let pop := budget.graphs.head!.nodes
  expect (pop.size == 7) "saved budget records"
  let some twice := pop.toList.find? (fun p => (p[0]!.lookup "Plan").get!.stack.length == 2)
    | throw <| IO.userError "missing undo stack"
  let take := fun (m : Flow.Model) (p : Flow.Population) (tag : String) => do
    let some a := (Flow.Host.available m p).find? (·.input.2.tag == tag)
      | throw <| IO.userError s!"missing flow action {tag}"
    let some b ← IO.ofExcept (Flow.Host.dispatch m p a)
      | throw <| IO.userError s!"refused flow action {tag}"
    pure b
  let first ← take budget.model twice "undo"
  let second ← take budget.model first.population "undo"
  expect (second.population == pop[1]! && first.work.isEmpty && second.work.isEmpty)
    "undo did not restore both records"
  let published ← take budget.model twice "Owner.Publish"
  expect ((published.population[0]!.lookup "Plan").get!.stack.isEmpty &&
    published.work.length == 1) "publishing must clear the undo stack"
  let recount ← read "recount"
  let orders ← check recount
  fails "failed 1 case" (run (recount.replace "offer Run.correct(1)" ""))
  fails "no reversible decision" (run (recount.replace "Run.reverse" "Run.undo"))
  fails "amount outside" (run (recount.replace "correct(1)" "correct(0)"))
  fails "limit 2048" (run (recount.replace "offer Run.correct(1)" "accept Run.correct"))
  let some pair := orders.graphs.head!.nodes.toList.find? (fun p => (p[0]!.lookup "Run").get!.credits == [1,1])
    | throw <| IO.userError "missing receipt after correction"
  let moves := (Flow.Host.available orders.model pair).filter (·.input.2.tag == "reverse")
  expect (moves.length == 2) "identical amounts hid one receipt"
  let reverse ← take orders.model pair "reverse"
  let amended ← check (recount.replace "offer Run.correct(1)" "offer Run.amend(5)")
  expect ((reverse.population[0]!.lookup "Run").get!.credits == [1] &&
    amended.graphs.head!.nodes.any (·.all amended.model.finished)) "receipt reversal or amendment"
  let timers ← check (← read "parallel")
  for v in [budget,orders,timers] do
    let file := dir / (v.name ++ ".lean")
    IO.FS.writeFile file v.certificate
    kernelCheck file
  IO.println "Independent timers, private undo and journal edits OK"

-- Compare both directions of the edge relation for each concrete price.
private def compareNumeric (v : Flow.Analysis) : IO Unit := do
  expect v.numeric.isNone "expected exhaustive search"
  let g := v.graphs.head!
  let plan ← IO.ofExcept (Flow.Numeric.discover v.model)
  let mut indices := #[]
  for pop in g.nodes do
    let some i := plan.nodes.findIdx? (·.contains pop)
      | throw <| IO.userError "missing interval"
    indices := indices.push i
  expect (indices.toList.eraseDups.length == plan.nodes.size) "unreachable interval"
  for i in [:g.nodes.size] do
    let edges := (g.edges[i]!.map (fun j => indices[j]!)).eraseDups.mergeSort
    expect (edges == plan.rows[indices[i]!]!.edges.mergeSort) s!"interval changed successors of {i}"

-- Different participants need different cuts. Reusing the cart's single
-- interval here would lose the desk's review branch.
private def numericThresholds (prices : String) : IO Unit := do
  let limit ← read "limit"
  let mixed := "flow Mixed {
    use Shop.Limit as Desk finish Auto | Review
    use Shop.Checkout as Cart finish Shipping | Review
    accept Desk.Desk.Request
    accept Cart.Shop.Hold
    accept Cart.Checkout.Paid
    check possible(Cart.Shipping and Desk.Review)
    check possible(Cart.Review and Desk.Auto)
    check eventually(finished) }"
  let v ← IO.ofExcept (Flow.reconstruct mixed [limit,prices])
  expect (v.numeric.isSome && v.graphs.head!.nodes.size == 15) "mixed numeric thresholds"
  let small := (limit.replace "50000" "4").replace "5000" "3"
  compareNumeric (← IO.ofExcept (Flow.reconstruct mixed [small,prices]))
  let triple := "flow Triple {
    use Shop.Limit as A finish Auto | Review
    use Shop.Limit as B finish Auto | Review
    use Shop.Limit as C finish Auto | Review
    accept A.Desk.Request
    accept B.Desk.Request
    accept C.Desk.Request
    check AF(finished) }"
  compareNumeric (← IO.ofExcept (Flow.reconstruct triple [small]))

-- Match payments against the addressed participant even when both carts
-- share the same session. A tied expiry must drain before the next payment.
private def pairedPayments (m : Flow.Model) : IO Unit := do
  let send := fun (p : Flow.Population) (delay : Nat) (who tag : String) (fields : Values) =>
    IO.ofExcept (Flow.Host.dispatch m p
      ⟨0,Flow.Host.atDelay m p[0]! delay,(who,⟨tag,fields⟩)⟩)
  let fields := fun (id price : Int) => [("session",Expr.num id),("amount",Expr.num price)]
  let commit := fun (r : IO (Option Flow.Batch)) => do
    let some b ← r | throw <| IO.userError "unexpected refusal"
    pure b
  let left ← commit (send (Flow.initial m 1) 0 "Cart" "Shop.Hold" (fields (-1) 4900))
  for id in [-1,-2] do
    let both ← commit (send left.population 0 "Second" "Shop.Hold" (fields id 490))
    let pay := fun p delay n => send p delay "Second" "Checkout.Paid" (fields id n)
    expect (← pay both.population 0 4900).isNone "used the other cart's amount"
    let paid ← commit (pay both.population 1800000 490)
    expect ((paid.population[0]!.lookup "Second").get!.state.tag == "Shipping") "deadline inclusive"
    let first ← commit (send both.population 1800001 "Cart" "after" [])
    fails "not permitted" (discard <| pay first.population 0 490)
    let second ← commit (send first.population 0 "Second" "after" [])
    let late ← commit (pay second.population 0 490)
    expect (late.work == [("Second",⟨"Desk.Reconcile",fields id 490⟩)]) "wrong review request"
    expect ((late.population[0]!.lookup "Cart").get!.state.tag == "Released") "wrong cart changed"

private def pairedNumericTests (dir : System.FilePath) (prices : String) : IO Unit := do
  let source ← read "advanced/paired-checkout"
  let small := ((prices.replace "999.99" "0.03").replace "49.00" "0.03").replace "4.90" "0.02"
  compareNumeric (← IO.ofExcept (Flow.reconstruct source [small]))
  numericThresholds small
  let capped := (source.replace "accept Cart.Shop.Hold"
    "capacity Reservations 1 when Cart.Held | Second.Held\n  accept Cart.Shop.Hold").replace
    "possible(Cart.Held and Second.Held)" "always(not (Cart.Held and Second.Held))"
  compareNumeric (← IO.ofExcept (Flow.reconstruct capped [small]))
  let pair ← Flow.analyze "docs/examples/advanced" source
  expect (pair.numeric.isSome && pair.graphs.head!.nodes.size == 61) "two wide checkout prices"
  pairedPayments pair.model
  pair.writeReviewed dir false
  let view ← IO.FS.readFile (dir / "PairedCheckout-Flow.review.md")
  expect (view.contains "Cart.Held(session = -1, amount = 1..99999), Second.Held(session = -2, amount = 1..99999)")
    "each participant needs its own range in the review"
  let path := dir / "Pair.lean"
  IO.FS.writeFile path pair.certificate
  kernelCheck path
  IO.println "Paired amounts, shared and distinct keys, capacity and simultaneous expiry OK"

private def numericFlowTests : IO Unit := IO.FS.withTempDir fun dir => do
  let refund ← read "refunds"
  let limit ← read "limit"
  let v ← Flow.analyze "docs/examples" refund
  expect (v.numeric.isSome && v.graphs.head!.nodes.size == 3) "wide refund range"
  let bad := refund.replace "possible(Desk.Review)" "always(not Desk.Review)"
  fails "amount = 5000" (discard <| Flow.analyze "docs/examples" bad)
  let check := fun src => Flow.reconstruct refund [src]
  let .error msg := check (limit.replace "when amount <" "when amount + 1 <")
    | throw <| IO.userError "unsafe partition of arithmetic guard"
  expect (msg.contains "inconclusive") "arithmetic guard must fall back safely"
  let large ← IO.ofExcept (check (limit.replace "50000" "1000000000"))
  let p := Flow.initial large.model 1
  let a : Flow.Host.Attempt := ⟨0,p[0]!,("Desk",⟨"Desk.Request",[("amount",.num 1000000000)]⟩)⟩
  let some batch ← IO.ofExcept (Flow.Host.dispatch large.model p a)
    | throw <| IO.userError "refused upper bound"
  expect (batch.population[0]!.head!.2.state.tag == "Review") "wrong branch at upper bound"
  for fs in [[],[("amount",Expr.num 0)],[("amount",.num 1000000001)],[("other",.num 1)],
      [("amount",.op "+" (.num 1) (.num 1))],[("amount",.num 1),("amount",.num 2)]] do
    let bad := {a with input := ("Desk",⟨"Desk.Request",fs⟩)}
    fails "not permitted" (discard <| IO.ofExcept (Flow.Host.dispatch large.model p bad))
  let path := dir / "Refunds.lean"
  IO.FS.writeFile path v.certificate
  kernelCheck path
  -- Keep the source, claims and graph intact, but falsify one interval.
  let damaged := v.certificate.replace "y ≤ 4999" "y ≤ 5000"
  expect (damaged != v.certificate) "stale numeric mutation"
  IO.FS.writeFile path damaged
  fails "Lean did not certify" (kernelCheck path)
  let source ← read "advanced/checkout"
  let checkout ← Flow.analyze "docs/examples/advanced" source
  expect (checkout.numeric.isSome && checkout.graphs.head!.nodes.size == 5) "wide timed checkout"
  let prices ← read "advanced/stripe"
  let scale := fun hi => Flow.reconstruct source
    [(((prices.replace "999.99" hi).replace "49.00" "0.03").replace "4.90" "0.02")]
  compareNumeric (← IO.ofExcept (scale "0.07"))
  -- Both prices fit the payload limit. One exceeds the configuration
  -- budget and the other exceeds the cumulative attempt budget.
  for hi in ["20.00","2.00"] do
    let compact ← IO.ofExcept (scale hi)
    expect (compact.numeric.isSome && compact.graphs.head!.nodes.size == 5) s!"checkout through {hi}"
  let c := Flow.initial checkout.model 1
  let post := fun (c : Flow.Population) (tag : String) (key amount : Int) =>
    IO.ofExcept (Flow.Host.dispatch checkout.model c
      ⟨0,c[0]!,("Cart",⟨tag,[("session",.num key),("amount",.num amount)]⟩)⟩)
  let some held ← post c "Shop.Hold" (-1) 4900 | throw <| IO.userError "hold refused"
  for (key,n) in [(-2,4900),(-1,490)] do
    expect (← post held.population "Checkout.Paid" key n).isNone "mismatched payment"
  let some paid ← post held.population "Checkout.Paid" (-1) 4900 | throw <| IO.userError "payment refused"
  expect (paid.population[0]!.head!.2.state.tag == "Shipping") "matching payment"
  let wrong := source.replace "always(not deadlock)" "always(not Cart.Review)"
  fails "+1800001 ms" (discard <| Flow.analyze "docs/examples/advanced" wrong)
  let path := dir / "Checkout.lean"
  IO.FS.writeFile path checkout.certificate
  kernelCheck path
  pairedNumericTests dir prices
  IO.println "Numeric intervals, matching payments, expiry and changed evidence OK"

private def flowTests : IO Unit := do
  let review ← read "review/flow"
  let dispatch ← read "dispatch/flow"
  let publication := Flow.analyze "docs/examples/review"
  let shipping := Flow.analyze "docs/examples/dispatch"
  let r ← publication review
  let d ← shipping dispatch
  expect (r.participants.length == 1 && r.graphs.head!.nodes.size == 4) "shared alias state"
  expect (d.graphs.map (·.nodes.size) == [3,8]) "wrong capacity graph"
  let nested ← publication (← read "review/release")
  expect (nested.graphs.map (·.nodes.size) == [6]) "wrong nested graph"
  expect (nested.checks.length == 4) "an inner check is missing"
  let two ← shipping "flow Two {
    use Dispatch as First
    use Dispatch as Second
    capacity Table 1 when First.Pack.Waiting | Second.Pack.Waiting
    check always(not (First.Pack.Waiting and Second.Pack.Waiting))
  }"
  expect (two.graphs.map (·.nodes.size) == [11,85]) "wrong capacity across inner flows"
  IO.FS.withTempDir fun dir => do
    r.write dir true
    d.write dir true
    nested.write dir true
    let path := dir / "Dispatch-Flow.lean"
    let file ← IO.FS.readFile path
    for theoremName in ["sourceDerived","schedulerExact","hostExact","hostVerified"] do
      expect (file.contains ("theorem " ++ theoremName)) s!"missing flow theorem {theoremName}"
    let edited := file.replace "capacity Bench 1" "capacity Bench 2"
    IO.FS.writeFile path edited
    fails "Fox.Embedding.chunks inputLines" (kernelCheck path)
    -- Replace the independent snapshot too. The graph still has to agree
    -- with the edited capacity, even with no snapshot mismatch.
    let deps := (d.participants.flatMap fun (_,r) => r.snapshot.source :: r.snapshot.libraries).eraseDups
    let changed := dispatch.replace "capacity Bench 1" "capacity Bench 2"
    IO.FS.writeFile path (edited.replace (Embedding.witness (dispatch :: deps)) (Embedding.witness (changed :: deps)))
    fails "fromText = evidence" (kernelCheck path)
    -- The certificate holds the inner flow too, so an input missing there changes the model.
    let path := dir / "Release-Flow.lean"
    let sources := nested.source :: nested.files
    let closed := sources.map (·.replace "  accept Legal.Reviewer.Sign" "")
    let edited := (← IO.FS.readFile path).replace "  accept Legal.Reviewer.Sign" ""
    IO.FS.writeFile path (edited.replace (Embedding.witness sources) (Embedding.witness closed))
    fails "fromText = evidence" (kernelCheck path)
  fails "finish hides" (discard <| publication (review.replace "finish Signed" "finish Pending"))
  fails "linked input" (discard <| publication (review.replace "accept Editorial.Desk" "accept Legal.Desk"))
  fails "internal refusal" (discard <| publication (review.replace "Legal.Desk.Submit" "Legal.Reviewer.Sign"
    |>.replace "accept Legal.Reviewer.Sign" "accept Legal.Desk.Submit"))
  fails "case index required" (discard <| shipping (dispatch.replace "Waiting[2]" "Waiting"))
  fails "case index outside" (discard <| shipping (dispatch.replace "Waiting[2]" "Waiting[3]"))
  fails "[2] Sale.Store.Purchase" (discard <| shipping (dispatch.replace "capacity Bench 1" "capacity Bench 2"))
  fails "forbidden combination" (discard <| shipping (dispatch.replace "capacity Bench 1 when Pack.Waiting"
    "avoid Sale.Confirmed and Pack.Waiting"))
  let temporal := dispatch.replace "check possible(Pack.Waiting)" "
    check AX(Pack.Waiting)
    check EX(Pack.Waiting)
    check AU(not finished,finished)
    check EU(not finished,Pack.Waiting)
    check EF(EG(finished))
    check AF(AG(finished))
    check AG(not deadlock)"
  discard <| shipping temporal
  let stuck := (dispatch.splitOn "accept Pack.Warehouse.Packed").head! ++ "
    check EX(deadlock) check EG(not finished) check AX(AX(deadlock)) }"
  discard <| shipping stuck
  fails "failed 1 case" (discard <| shipping (stuck.replace "EX(deadlock)" "AF(finished)"))
  let concrete := stuck.replace "accept Sale.Store.Purchase"
    "offer Sale.Store.Purchase(parcel = \"A\") offer Pack.Warehouse.Packed(parcel = \"B\")"
  discard <| shipping concrete
  fails "failed 1 case" (discard <| shipping (concrete.replace "\"B\"" "\"A\""))
  let timeout := "flow Escalation {
    use Support.Triage as Help finish ReplyRequested
    accept Help.Customer.Ask
    accept Help.Human.Answered
    check AX(AX(Help.WaitingForHuman))
    check AF(finished) }"
  discard <| Flow.analyze "docs/examples" timeout
  IO.println "Flows, alias isolation, capacity, offers, expiry and temporal assertions OK"

-- Losing the annotation can silently disable undo while every local VC
-- stays true. Exercise the concrete program reconstructed in the proof.
private def undoProofCheck := "
namespace Generated
open Fox
example : typedProgram.runtime.canUndo = true := by rfl
example : (let draft := fun n => Record.mk \"Draft\" [(\"limit\",.num 50),(\"used\",.num n)]
           let base : Conformance.Book := {frame := ⟨{tag := \"fresh\"},[]⟩}
           let cmds : List (Runtime.Command Record) := [
             ⟨\"1\",0,0,.event ⟨\"Owner.Open\",[(\"limit\",.num 50)]⟩⟩,
             ⟨\"2\",1,1,.event ⟨\"Owner.Reserve\",[(\"units\",.num 20)]⟩⟩,
             ⟨\"3\",2,2,.undo⟩]
           match Conformance.execute typedProgram.runtime base cmds with
           | .error _ => false
           | .ok (batches,b) =>
             batches == [[.commit (draft 0) []],[.commit (draft 20) []],[.commit (draft 0) []]] &&
             b.frame.current == draft 0 && b.frame.stack.isEmpty && b.outbox.isEmpty &&
             b.revision == 3) = true := by decide +kernel
end Generated"

private def exampleTest (name : String) : IO Unit := do
  let r ← analyze (← read name)
  IO.FS.withTempDir fun dir => do
    if name == "budget" then
      let path := dir / "Budget.lean"
      IO.FS.writeFile path (r.certificate ++ undoProofCheck)
      kernelCheck path
    else r.write dir true
  if name == "refund" then disagree r
  IO.println s!"Lean checked {r.program.name} ({r.findings.size} formulas, {r.examples + r.histories} traces)"

-- Each group has independent fixtures. CI reads this list so a new group
-- automatically runs both locally and on its own runner.
private def suites : List (String × IO Unit) := [
  ("numeric", numericFlowTests),
  ("histories", do historyTests; attemptTests),
  ("searches", do historyExtensionTests; historyCycleTests; historyEditTests),
  ("growth", historyGrowthTests),
  ("conditional", historyConditionalTests),
  ("fields", do fieldTests; applicationTests; extensionProofTests),
  ("timers", do clockZoneTests; batchTests; temporalTests),
  ("flows", do flowTests; flowHistoryTests),
  ("evidence", do
    syntaxTests
    reviewTests
    mutations
    certificateTests
    extensions
    dayTimer
    mistranslation
    exampleTest "refund"
    exampleTest "credit"),
  ("processes", ["heartbeat", "polling", "budget", "delivery", "manufacturing"].forM exampleTest),
  ("printing", exampleTest "printing"),
  ("support", exampleTest "support"),
  ("retry", exampleTest "retry"),
  ("fulfillment", exampleTest "replay/fulfillment")
]

private def runSuite (name : String) (test : IO Unit) : IO Unit := do
  let start ← IO.monoMsNow
  IO.println s!"Running {name}"
  (← IO.getStdout).flush
  try test
  catch err => throw <| IO.userError s!"{name} failed: {err}"
  IO.println s!"{name} passed in {(← IO.monoMsNow) - start}ms"

open Std.Async in
def main (args : List String) : IO Unit := do
  match args with
  | ["--list"] => IO.println (Lean.toJson (suites.map Prod.fst)).compress
  | [name] =>
    let some test := suites.lookup name | throw <| IO.userError s!"unknown test suite {name}"
    runSuite name test
  | [] =>
    let jobs : Array (Async Unit) := suites.toArray.map fun (name, test) => liftM (runSuite name test)
    discard <| (Async.concurrentlyAll jobs).block
  | _ => throw <| IO.userError "usage: lake test [-- SUITE | -- --list]"
