import TestSupport.Proof

open Fox TestSupport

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
  let mixed ← IO.FS.readFile "tests/cases/names.fox"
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
  expect (replayModel ⟨"bogus", .op (.cmp .gt) (.var "x") (.num 5), true⟩ ["x","2"]).toOption.isNone "forged SAT witness"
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

def main : IO Unit := do
  syntaxTests
  certificateTests
  mutations
  extensions
  dayTimer
  mistranslation
