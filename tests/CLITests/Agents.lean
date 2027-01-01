import TestSupport.CLI

open Lean

namespace CLITests

private def requestText (rows : List Json) : String :=
  "\n".intercalate (rows.map Json.compress)

private def lastString (json : Json) (path : String) : IO String := do
  let some last := (← items json path).back?
    | throw <| IO.userError s!"{path} is empty"
  IO.ofExcept last.getStr?

/-- The only diagnostic of a result. -/
private def diagnostic (row : Json) : IO Json := do
  let #[issue] ← items row "diagnostics"
    | throw <| IO.userError s!"expected one diagnostic in {row.compress}"
  return issue

private def errors : IO Unit := do
  let source ← IO.FS.readFile limit
  expect (← one #["parse", "-"] (stdin := source)) <| json% {kind: "process"}
  expect (← one #["decide"] 2) <| json% {status: "invalid"}
  let unfinished ← one #["check", "-"] 1 "module X"
  same (← get unfinished "diagnostics.0.code") "syntax"
  let broken ← one #["check", "-"] 1 (← swap source "amount < 5000 ->" "amount <= 5000 ->")
  expect broken <| json% {status: "failed", diagnostics: [{
    code: "contract", line: 9, contract: "AtLimitOrMore",
    expected: {state: {tag: "Review"}}, actual: {state: {tag: "Auto"}}}]}
  same (← get broken "diagnostics.0.input.event.fields") <| json% {amount: 5000}
  let weak ← before source "contracts complete"
  expect (← one #["check", "-"] (stdin := weak)) <| json% {status: "partial"}
  let issue ← diagnostic (← one #["check", "--strict", "-"] 1 weak)
  require (!(← items issue "report.coverage.gaps").isEmpty) "the report names no gaps"

private def scan : IO Unit := do
  let results ← rows #["check", "--strict", "docs/examples/dispatch"]
  expect (.arr results) <| json% [{kind: "flow"}, {kind: "process"}, {kind: "process"}]
  let some graph := (← items (.arr results) "0.graphs").back?
    | throw <| IO.userError "the flow has no graphs"
  expect graph <| json% {cases: 2}
  let source ← swap (← IO.FS.readFile "docs/examples/dispatch/flow.fox") "Bench 1" "Bench 2"
  let issue ← diagnostic (← one #["check", "-"] 1 source "docs/examples/dispatch")
  require (!(← items issue "trace").isEmpty) "the flow error has no trace"
  IO.FS.withTempDir fun dir => do
    expect (← one #["check", dir.toString] 1) <| json% {status: "failed"}
    IO.FS.createDir (dir / "nested")
    IO.FS.writeFile (dir / "nested" / "bad.fox") "module"
    IO.FS.writeFile (dir / "ok.fox") (← IO.FS.readFile limit)
    IO.FS.writeBinFile (dir / "bad_encoding.fox") ⟨#[0xff]⟩
    discard <| run {cmd := "ln", args := #["-s", dir.toString, s!"{dir}/link"]}
    let results ← rows #["check", "--strict", dir.toString] 1
    expect (.arr results) <| json% [{status: "failed"}, {status: "failed"}, {status: "ok"}]

private def checkout (source : String) (code : UInt32 := 0) (strict : Array String := #[]) :
    IO Json :=
  one (#["check"] ++ strict ++ #["-"]) code source "docs/examples/advanced"

private def numericLimit : IO Unit := do
  let single ← checkout (← IO.FS.readFile "docs/examples/advanced/checkout.fox")
  same (← get single "graphs") <| json% [{cases: 1, configurations: 5}]
  let pair ← IO.FS.readFile "docs/examples/advanced/paired-checkout.fox"
  same (← get (← checkout pair (strict := #["--strict"])) "graphs")
    <| json% [{cases: 1, configurations: 61}]
  -- Another cart can act before the first reaches review.
  let wrong ← diagnostic (← checkout (← swap pair "AF(Cart.Review)" "AX(Cart.Review)") 1)
  expect wrong <| json% {code: "flow"}
  contains (← lastString wrong "trace") "+1800001 ms Cart.after"
  contains (← lastString wrong "notes") "Second.fresh"
  let multiple ← checkout (code := 3) <|
    ← swap pair "check possible(Cart.Held and Second.Held)" "check 2 cases AX(AX(deadlock))"
  expect multiple <| json% {status: "inconclusive"}
  let issue ← diagnostic multiple
  expect issue <| json% {code: "budget", line: 7}
  same (← get issue "budget") <| json% {
    search: "explicit", resource: "fieldValues", endpoint: "Second.Checkout.Paid",
    field: "amount", count: 99999, limit: 2048}
  require ((← items issue "notes").contains "numeric partitioning requires one case after cutoff")
    s!"unexpected notes in {issue.compress}"

private def numericConstraints : IO Unit := do
  let pair ← IO.FS.readFile "docs/examples/advanced/paired-checkout.fox"
  let accept := "  accept Cart.Shop.Hold"
  let forbidden ← diagnostic <| ← checkout (code := 1) <|
    ← swap pair accept s!"  avoid Cart.Held and Second.Held\n{accept}"
  contains (← string forbidden "message") "forbidden combination"
  contains (← string forbidden "notes.0") "Second.Shop.Hold"
  contains (← string forbidden "notes.0") "Cart.Shop.Hold"
  let third ← diagnostic <| ← checkout (code := 3) <| ← swap pair accept
    s!"  use Shop.Checkout as Last finish Shipping | Review\n  accept Last.Shop.Hold\n{accept}"
  expect third <| json% {code: "budget"}
  require ((← items third "notes").contains
    "numeric partitioning requires a finite clock plan without clock zones")
    s!"unexpected notes in {third.compress}"

/-- Check a flow that must exceed a search budget. -/
private def overBudget (dir : System.FilePath) (flow : String) : IO Json := do
  let result ← one #["check", "-"] 3 flow dir
  expect result <| json% {status: "inconclusive", diagnostics: [{code: "budget"}]}
  diagnostic result

private def pairFlow (steps : String) := s!"flow Pair \{
  use Watch as Left finish Done
  use Watch as Right finish Done
  accept Left.S.Begin
{steps}
}"

private def payloadBudget : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "watch.fox") "module Watch
key K
type Amount = Int[1..50]
source S = Begin(n: Amount, m: Amount)
process P by K {
  state Done
  start S.Begin(n, m) -> Done
  otherwise reject Bad
}"
  let issue ← overBudget dir (pairFlow "  check AF(finished)")
  expect issue <| json% {line: 4, budget: {
    endpoint: "Left.S.Begin", field: "m", resource: "payloads", count: 2500, limit: 2048}}
  same (← get issue "budget.factors") <| json% {n: 50, m: 50}
  require ((← items issue "notes").contains
    "numeric flow partition requires at most one key and one bounded number in S.Begin")
    s!"unexpected notes in {issue.compress}"

private def keyBudget : IO Unit := IO.FS.withTempDir fun dir => do
  -- The first row fits. Once a key is live, matching it and submitting another key count separately.
  IO.FS.writeFile (dir / "watch.fox") "module Watch
key Ticket
type Amount = Int[1..1025]
source S = Ask(id: Ticket) | Begin(id: Ticket, amount: Amount)
process Payment by Ticket {
  state Due(id: Ticket) | Done
  start S.Ask(id) -> Due(id)
  in Due(id) {
    on S.Begin {
      matching id else -> reject Wrong
      -> Done
    }
  }
  otherwise reject Bad
}"
  let live := pairFlow "  accept Left.S.Ask\n  check possible(Left.Done)"
  same (← get (← one #["check", "-"] 0 live dir) "graphs.0.configurations") 3
  let issue ← overBudget dir <|
    pairFlow "  accept Left.S.Ask\n  check 2 cases AX(AX(deadlock))"
  expect issue <| json% {line: 4, budget: {count: 2050}}
  same (← get issue "budget.factors") <| json% {amount: 1025, "key patterns": 2}
  contains (← string issue "notes.1") "Left.S.Ask"

private def configurationBudget : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "watch.fox") "module Watch
key K
type Amount = Int[1..2000]
source S = Begin(n: Amount)
process P by K {
  state Done(n: Amount)
  start S.Begin(n) -> Done(n)
  otherwise reject Bad
}"
  let reduced ← one #["check", "-"] 0 (pairFlow "  check possible(Left.Done)") dir
  same (← get reduced "graphs.0.configurations") 2
  let issue ← overBudget dir (pairFlow "  offer Left.S.Begin(n = 1) check AF(finished)")
  expect issue <| json% {line: 5}
  same (← get issue "budget") <| json% {
    search: "explicit", resource: "configurations", count: 2001, limit: 2000, slots: 1}
  contains (← string issue "notes.0") "fresh ->"
  expect (← overBudget dir (pairFlow "  check 1000000 cases AX(AX(deadlock))"))
    <| json% {line: 5, budget: {resource: "participantRecords", count: 2000000}}

private def clockBudget : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "handoff.fox") (← IO.FS.readFile "docs/examples/handoff.fox")
  let issue ← overBudget dir "flow Wait {
  use Help.Handoff as A finish Done | Queued
  use Help.Handoff as B finish Done | Queued
  use Help.Handoff as C finish Done | Queued
  accept A.Desk.Ask
  accept B.Desk.Ask
  accept C.Desk.Ask
  check 513 cases AX(AX(deadlock))
}"
  expect issue <| json% {line: 8}
  same (← get issue "budget") <| json% {
    search: "zones", resource: "predecessorSlots", count: 263169, limit: 262144, slots: 513}

private def assertionBudget : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "handoff.fox") (← IO.FS.readFile "docs/examples/handoff.fox")
  IO.FS.writeFile (dir / "counter.fox") "module Count
key Task
type Step = Int[1..66]
source S = Begin | Next
process Work by Task {
  state Counting(n: Step) | Done
  start S.Begin -> Counting(n = 1)
  in Counting(n) {
    on S.Next {
      when n < 66 -> Counting(n = n + 1)
      else -> Done
    }
    after 1min -> Done
  }
  otherwise reject Bad
}"
  let issue ← overBudget dir "flow Wait {
  use Count as A finish Done
  use Help.Handoff as B finish Queued
  use Help.Handoff as C finish Queued
  accept A.S.Begin
  accept A.S.Next
  accept B.Desk.Ask
  accept C.Desk.Ask
  check AF(A.Done)
}"
  -- The solver reports one stop condition for both fixed point bounds, so the budget shows both.
  expect issue <| json% {line: 9, budget: {
    search: "zones", resource: "assertion", roundLimit: 64, extraLimit: 4096}}
  let budget ← get issue "budget"
  require ((← IO.ofExcept (budget.getObjValAs? Nat "controls")) > 0) "no controls were counted"
  require ((field? budget "count").isNone) s!"unexpected count in {budget.compress}"

private def sharedLine : IO Unit := IO.FS.withTempDir fun dir => do
  let policy := s!"{dir}/inline.fox"
  IO.FS.writeFile policy
    (← swap (← IO.FS.readFile limit) "-> Auto\n    else" "-> Auto else")
  let result ← one #["replay", "--coverage", "--exact", policy, "docs/examples/replay/limit.json",
    "docs/examples/replay/limit.jsonl"]
  expect result <| json% {branchCoverage: {hits: [
    {line: 9, kind: "when", index: 1}, {line: 9, kind: "else", index: 2}]}}

private def compare (file source : String) (code : UInt32 := 1) : IO Json :=
  one #["diff", file, "-"] code source

private def hasChange (result : Json) (kind : String) : IO Unit := do
  let kinds ← (← items result "changes").mapM (string · "kind")
  require (kinds.contains kind) s!"expected a {kind} change, got {kinds}"

private def diff : IO Unit := do
  let source ← IO.FS.readFile limit
  expect (← compare limit ("\n" ++ source) 0) <| json% {status: "unchanged"}
  expect (← compare limit (← swap source "< 5000 ->" "<= 4999 ->") 0) <| json% {changes: []}
  let moved ← compare limit (← swap (← swap source "< 5000" "<= 5000") ">= 5000" "> 5000")
  expect moved <| json% {status: "changed"}
  let #[prior] := (← items moved "changes").filter
      fun change => field? change "kind" == some "prior_contract"
    | throw <| IO.userError s!"expected one prior contract in {moved.compress}"
  expect prior <| json% {contract: "AtLimitOrMore", input: {event: {fields: {amount: 5000}}}}
  hasChange (← compare limit (← before source "contracts complete")) "weaker_coverage"
  hasChange (← compare limit (← swap source "50000" "60000")) "schema"
  expect (← compare limit (← swap source "amount < 5000 ->" "amount <= 5000 ->"))
    <| json% {status: "failed"}
  let handoff := "docs/examples/handoff.fox"
  let later ← compare handoff (← swap (← IO.FS.readFile handoff) "5min" "10min")
  require ((← items later "changes").any
    fun change => field? change "afterMs" == some 600000)
    s!"no change at the new deadline in {later.compress}"

private def changeOf (report : Json) (name : String) : IO Json := do
  let some item := (← items report "changes").find? (fun row => field? row "kind" == some (toJson name))
    | throw <| IO.userError s!"missing {name}: {report.compress}"
  return item

private def contracts : IO Unit := do
  let file := "runtime/examples/expenses.fox"
  let src ← IO.FS.readFile file
  let adjust := fun threshold => compare file (src.replace ">= 10000" threshold)
  let weaker ← adjust ">= 20000"
  expect weaker <| json% {sharedRouteDecisions: "same", certified: false}
  expect (← changeOf weaker "policy") <| json% {name: "authority", beforeLine: 8}
  expect (← changeOf weaker "scope_lost") <| json% {
    contract: "ProtectDirector", field: "event.amount", decisionChanged: false,
    intervals: [{"from": 10000, through: 19999}], independentExact: ["Check"]}
  expect (← changeOf (← adjust ">= 7500") "scope_gained") <| json% {
    contract: "ProtectDirector", intervals: [{"from": 7500, through: 9999}]}
  let eq ← adjust "> 9999"
  hasChange eq "scope_equivalent"
  require (!(← items eq "changes").any (fun c =>
    (["scope_lost", "scope_gained", "decision"] : List Json).contains ((field? c "kind").getD .null))) "false semantic change"
  let replies ← compare file (← swap src "must not emit Cashier.Pay" "must commit to Review requests any")
  expect (← changeOf replies "permission_gained") <| json% {
    decisionChanged: false, alsoBlockedBy: ["Check"], hypotheticalAnswer: {requests: [{tag: "Cashier.Pay"}]}}
  hasChange replies "permission_lost"
  -- A threshold on an expression is not necessarily a cut in the input.
  let shifted ← adjust "+ 100 >= 10000"
  let witness ← changeOf shifted "scope_gained"
  require ((field? witness "intervals").isNone) "reported an unverified interval"
  let payments := "runtime/examples/payment.fox"
  let base ← IO.FS.readFile payments
  let raised ← compare payments (← swap base "most 1" "most 2")
  expect raised <| json% {sharedRouteDecisions: "same"}
  expect (← changeOf raised "request_limit") <| json% {port: "Bank.Transfer",
    beforeLimit: 1, afterLimit: 2, firstChangedCount: 2, weaker: true}
  let extra ← compare payments (← swap base "stage: Stage)\n\nprocess"
    "stage: Stage) | Deposit(amount: Cents)\n\nprocess")
  expect extra <| json% {sharedRouteDecisions: "not_compared"}
  expect (← changeOf extra "new_request") <| json% {port: "Bank.Deposit",limitedPorts: ["Bank.Transfer"]}
  let gate := "docs/examples/advanced/github.fox"
  let edit ← swap (← IO.FS.readFile gate) "Waiting | Approved | Tested | Ready" "Waiting | Approved | Ready"
  let result ← compare gate edit
  expect result <| json% {sharedRouteDecisions: "different"}
  expect (← changeOf result "fallback") <| json% {state: "Tested", event: "Repo.Change"}
  expect (← changeOf result "work_trace") <| json% {start: "fresh", steps: [
    {event: {port: "Repo.Open", fields: {revision: 7}}}, {event: {port: "CI.Pass"}},
    {fellThrough: true, event: {port: "Repo.Change", fields: {revision: 8}}, after: {reason: "Blocked"}},
    {event: {port: "Review.Approve"}}, {before: {reason: "Blocked"},
      after: {requests: [{tag: "GitHub.RequestMerge", fields: {revision: 7}}]}}]}

private def turn (request : Json) (code : UInt32 := 0) : IO Json :=
  one #["decide", "docs/examples/handoff.fox", "--input", "-"] code
    (Json.mergeObj (json% {state: "Waiting"}) request).compress

private def requestErrors : IO Unit := do
  let check := fun (name : String) (data : Json) (parts : List String) => do
    let row ← one #["decide","docs/examples/" ++ name ++ ".fox","--input","-"] 1 data.compress
    expect row <| json% {status: "failed"}
    require (field? row "answers").isNone "malformed request produced a decision"
    let message ← string (← diagnostic row) "message"
    for part in parts do contains message part
  check "deadline" (json% {
    state: "Waiting", fields: {attempt: "2"}, ageMs: 1, event: "Desk.Retry"})
    ["$.fields.attempt", "Attempt", "1 through 2"]
  check "deadline" (json% {
    state: "Waiting", fields: {attempt: 2}, ageMs: 1,
    event: {port: "Agent.Ready", fields: {attempt: "2"}}})
    ["$.event.fields.attempt", "Attempt", "1 through 2"]
  check "deadline" (json% {state: "Waiting", fields: {attempt: 2}, event: "wake"})
    ["$.ageMs", "Waiting", "300001"]
  check "budget" (json% {state: "fresh", event: "undo",
    stack: [{state: "fresh"}, {state: "Draft", fields: {limit: 5, used: "1"}}]})
    ["$.stack[1].fields.used", "Units", "0 through 1000"]
  check "budget" (json% {state: "fresh", event: "undo", stack: [{state: "Oops"}]})
    ["$.stack[0].state","unknown state"]
  check "budget" (json% {state: "fresh", event: "undo",
    stack: [{state: "Draft", fields: {limit: 4, used: 8}}]})
    ["$.stack[0].fields","invariant","Draft"]
  check "budget" (json% {state: "fresh", event: "Clerk.Start"})
    ["$.event","unknown port"]
  check "fees" (json% {state: "fresh", event: {port: "Checkout.Charge", fields: {amount: "9.0"}}})
    ["$.event.fields.amount", "Money", "0.00 through 999.99", "2 fractional digits"]
  check "fees" (json% {state: "fresh", event: "Checkout.Charge"})
    ["missing $.event.fields.amount", "Money"]

private def turns : IO Unit := do
  expect (← turn <| json% {event: "wake", ageMs: 300000}) <| json% {wakeInMs: 1}
  expect (← turn <| json% {event: "AI.Answer", ageMs: 300000}) <| json% {state: "Done"}
  let late ← turn <| json% {event: "AI.Answer", ageMs: 300001}
  expect late <| json% {state: "Queued", reason: "Closed",
    answers: [{decision: "commit"}, {decision: "reject"}]}
  same (← get late "requests") <| json% [{fields: {}, port: "Human.Assign"}]
  discard <| turn (json% {event: "AI.Answer"}) 1
  discard <| turn (json% {event: "after", ageMs: 42}) 1
  discard <| turn (json% {event: "AI.Answer", ageMs: 42, unexpected: true}) 1
  let args := #["decide", "docs/examples/replay/fulfillment.fox", "--input", "-"]
  let request := (json% {state: "fresh",
    event: {port: "Shop.Paid", fields: {order: "A", amount: "42.00"}}}).compress
  let paid ← one args (stdin := request)
  expect paid <| json% {fields: {amount: "42.00"}}
  same (← get paid "requests.0.fields") <| json% {order: "A"}
  discard <| one args 1 (← swap request "42.00" "42.0")

private def batches : IO Unit := do
  let args := #["decide", "docs/examples/handoff.fox", "--input", "-"]
  let answer (age : Nat) := (json% {state: "Waiting", ageMs: $age, event: "AI.Answer"}).compress
  let wake (age : Nat) := (json% {state: "Waiting", ageMs: $age, event: "wake"}).compress
  let requests := [answer 300000, "{broken", answer 300001, wake 1, wake 300001]
  let results ← rows (args ++ #["--batch", "--explain"]) 1 ("\n".intercalate requests)
  let #[onTime, bad, late, idle, awake] := results
    | throw <| IO.userError s!"expected 5 rows, got {results.size}"
  expect (.arr results) <| json% [
    {inputLine: 1}, {inputLine: 2}, {inputLine: 3}, {inputLine: 4}, {inputLine: 5}]
  expect bad <| json% {status: "failed"}
  expect onTime <| json% {state: "Done"}
  same (← get onTime "explanations.0.contracts.0.name") "Reply"
  expect idle <| json% {explanations: []}
  same (← get awake "explanations") (.arr #[← get late "explanations.0"])
  expect late <| json% {explanations: [
    {state: "Waiting", event: "after", kind: "expiry", line: 13, deadlineMs: 300000},
    {state: "Queued", event: "AI.Answer", kind: "process default", line: 15}]}
  same (← get late "explanations.0.contracts.0.line") 22
  same (← get late "explanations.1.contracts.0.line") 18
  let baseline ← one args (stdin := answer 300001)
  same late <| baseline.mergeObj <| json% {
    inputLine: 3, explanations: $(← get late "explanations")}
  require ((field? baseline "inputLine").isNone) "a single turn names an input line"
  require ((field? baseline "explanations").isNone)
    "a turn without --explain has explanations"
  discard <| one (args ++ #["--batch"]) 1
  discard <| one (args ++ #["--batch", "--batch"]) 2
  discard <| one #["decide", "--batch", "-", "--input", "-"] 2
  IO.FS.withTempDir fun dir => do
    let input := s!"{dir}/in.jsonl"
    IO.FS.writeFile input s!"{answer 300000}\n{answer 300001}\n"
    expect (.arr (← rows #["decide", "--batch", "docs/examples/handoff.fox", "--input", input]))
      <| json% [{state: "Done"}, {state: "Queued"}]
    let weak ← before (← IO.FS.readFile limit) "contracts complete"
    let problem ← one #["decide", "--batch", "-", "--input", input] 1 weak
    require ((field? problem "inputLine").isNone) "a policy error names an input line"
    same (← get problem "diagnostics.0.code") "coverage"

/-- Every step that `cases` prints gets the same answer from `decide`. -/
private def exported (file : String) : IO Unit := do
  let mut steps := #[]
  for case in ← items (← parse (← vowfox #["cases", file])) "cases" do
    steps := steps ++ (← items case "steps")
  let requests ← steps.toList.mapM (get · "request")
  let replies ← rows #["decide", "--batch", file, "--input", "-"] 1 (requestText requests)
  require (replies.size == steps.size) s!"{steps.size} steps got {replies.size} answers"
  for step in steps, reply in replies do
    let wanted ← get step "expect"
    if wanted == json% {decision: "invalid"} then expect reply <| json% {status: "failed"}
    else expect reply (wanted.mergeObj <| json% {status: "ok"})

private def limits (file name field : String) (wanted : Json) : IO Unit := do
  let cases ← items (← parse (← vowfox #["cases", file])) "cases"
  let mut found := #[]
  for case in cases do
    if (← string case "name").startsWith name then
      found := found.push (← get case s!"steps.0.request.{field}")
  same (Json.arr found) wanted

private def committedCases : IO Unit := do
  let saved := "docs/examples/typescript/refund.cases.json"
  let printed ← vowfox #["cases", "docs/examples/refund.fox"]
  require (printed == (← IO.FS.readFile saved)) s!"{saved} is out of date, print it again"

private def branchOrigins : IO Unit := do
  let draft := json% {state: "Draft", fields: {limit: 50, used: 3}}
  let reserve (units : Nat) := draft.mergeObj <| json% {
    event: {port: "Owner.Reserve", fields: {units: $units}}}
  let requests := [reserve 0, reserve 1, reserve 50, draft.mergeObj <| json% {event: "undo"}]
  let results ← rows #["decide", "--batch", "--explain", "docs/examples/budget.fox", "--input", "-"]
    (stdin := requestText requests)
  for result in results, kind in ["require", "when", "else", "undo"] do
    same (← get result "explanations.0.kind") kind
  let #[_, _, _, undone] := results
    | throw <| IO.userError s!"expected 4 rows, got {results.size}"
  expect undone <| json% {reason: "NothingToUndo"}
  require ((field? (← get undone "explanations.0") "line").isNone)
    "an undo has no source line"

private def branchIdentity (branch : Json) : IO String := do
  return s!"{← get branch "state"} {← get branch "event"} {← get branch "index"}"

/-- The case mapping rejects mismatched keys before these branches can run. -/
private def wrongOrder : IO Unit := do
  let file := "docs/examples/replay/fulfillment.fox"
  let replay ← one #["replay", "--coverage", "--exact", file, "docs/examples/replay/fulfillment.json",
    "docs/examples/replay/fulfillment.jsonl"]
  expect replay <| json% {branchCoverage: {covered: 22, total: 27}}
  let shipped := json% {port: "Depot.Shipped", fields: {order: "Other"}}
  let refunded := json% {port: "Bank.Refunded", fields: {order: "Other", amount: "42.00"}}
  let attempted := json% {order: "Private", amount: "42.00", attempt: 2}
  let requests := [
    json% {state: "Packing", ageMs: 0, fields: $attempted, event: $shipped},
    json% {state: "Cancelling", ageMs: 0, fields: $attempted, event: $shipped},
    json% {state: "AwaitingShipment", ageMs: 0, fields: {order: "Private"}, event: $shipped},
    json% {state: "Review", ageMs: 0, fields: $attempted, event: $shipped},
    json% {state: "Refunding", ageMs: 0, fields: {order: "Private", amount: "42.00"},
      event: $refunded}]
  let results ← rows #["decide", "--batch", "--explain", file, "--input", "-"]
    (stdin := requestText requests)
  let missed ← (← items replay "branchCoverage.missed").toList.mapM branchIdentity
  let reached ← results.toList.mapM fun result => do
    branchIdentity (← get result "explanations.0")
  require (missed.mergeSort == reached.mergeSort) s!"missed {missed}, reached {reached}"
  for result in results do
    expect result <| json% {reason: "WrongOrder", requests: []}
    same (← get result "explanations.0.kind") "matching"
    require (!(← get result "explanations").compress.contains "Private")
      "an explanation shows a private key"

private def branchCoverage : IO Unit := do
  let args := #["replay", "--coverage", "--exact", "docs/examples/handoff.fox",
    "docs/examples/replay/handoff.json"]
  let log := "docs/examples/replay/handoff.jsonl"
  expect (← one (args.push log)) <| json% {duplicates: 1, branchCoverage: {
    covered: 4, total: 4, missed: [], defaults: [{line: 15}]}}
  let partialReplay ← one #["replay", "--coverage", "--exact", "docs/examples/printing.fox",
    "docs/examples/replay/printing.json", "docs/examples/replay/printing.jsonl"]
  expect partialReplay <| json% {branchCoverage: {
    covered: 3, total: 6, missed: [{line: 17}, {line: 19}, {line: 22}]}}
  let [onTime, late, _, unsure] ← lines log
    | throw <| IO.userError s!"{log} should have four cases"
  -- Wrong work after a retry. The event index counts the retry, the trace leaves it out.
  let answer := (← get (← parse late) "events.1").mergeObj <|
    json% {requests: [{port: "Human.Assign"}]}
  let unsure ← parse unsure
  let bad := unsure.mergeObj <| json% {
    weight: 3, events: $((← items unsure "events").push answer)}
  IO.FS.withTempDir fun dir => do
    let path := s!"{dir}/test.jsonl"
    IO.FS.writeFile path s!"{onTime}\n{bad.compress}"
    let result ← one (args.push path) 1
    expect result <| json% {matched: 1, disagreed: 3, reasons: [{logLine: 2, event: 4}],
      branchCoverage: {hits: [{line: 9}, {line: 11}], missed: [{line: 12}, {line: 13}],
        defaults: []}}
    require ((← items result "reasons.0.trace").size == 3) "the trace should have three steps"

private def linkedCoverage : IO Unit := do
  let args := #["replay", "--exact", "--coverage", "docs/examples/dispatch/flow.fox",
    "docs/examples/replay/dispatch.json"]
  let log := "docs/examples/replay/dispatch.jsonl"
  let report ← get (← one (args.push log)) "branchCoverage"
  expect report <| json% {covered: 4, total: 4, committedBatches: 4, participants: {Pack: {
    commits: [{line: 9}, {line: 13}], refusals: [{line: 12}], rolledBack: [{line: 9}]}}}
  same (← get report "blocked") <| json% {capacity: 1, refusal: 1, finished: 0}
  let cart ← get (← one #["replay", "--coverage", "--exact", "docs/examples/advanced/checkout.fox",
    "docs/examples/replay/checkout.json", "docs/examples/replay/checkout.jsonl"]) "branchCoverage"
  expect cart <| json% {covered: 4, total: 10}
  let kinds ← (← items cart "participants.Cart.hits").mapM (string · "kind")
  require (kinds.contains "expiry") s!"no expiry in {kinds}"
  IO.FS.withTempDir fun dir => do
    let path := s!"{dir}/scenarios.jsonl"
    let source ← IO.FS.readFile log
    let recorded ← parse source
    let first ← get recorded "events.0"
    let closed := first.mergeObj <| json% {outcome: "blocked"}
    IO.FS.writeFile path (recorded.mergeObj <| json% {events: [$first, $closed]}).compress
    expect (← one (args.push path)) <| json% {branchCoverage: {blocked: {finished: 1}, covered: 2}}
    IO.FS.writeFile path <| ← swap source
      "[{\"port\":\"Pack.Transport.Collect\",\"fields\":{\"parcel\":\"B\"}}]" "[]"
    let bad ← get (← one (args.push path) 1) "branchCoverage"
    expect bad <| json% {covered: 0, committedBatches: 0}
    same (← get bad "blocked") <| json% {capacity: 0, refusal: 0, finished: 0}

/-- Two aliases of one process compete for one slot. The second has a proposal but no hit. -/
private def sharedSlot : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "limit.fox") (← IO.FS.readFile limit)
  let policy := s!"{dir}/both.fox"
  IO.FS.writeFile policy "flow Both {
  use Shop.Limit as First finish Review
  use Shop.Limit as Second finish Review
  capacity Desk 1 when First.Auto | Second.Auto
  offer First.Desk.Request(amount = 1)
  offer Second.Desk.Request(amount = 1)
  check possible(First.Auto)
}"
  let mapping := s!"{dir}/map.json"
  IO.FS.writeFile mapping (json% {events: [
    {label: "First", port: "First.Desk.Request"},
    {label: "Second", port: "Second.Desk.Request"}]}).compress
  let path := s!"{dir}/scenarios.jsonl"
  let states := json% {First: "Auto", Second: "fresh"}
  IO.FS.writeFile path (json% {key: "one", cases: 1, events: [
    {case: 1, afterMs: 0, name: "First", fields: {amount: 1}, outcome: "commit", requests: [],
      states: $states},
    {case: 1, afterMs: 0, name: "Second", fields: {amount: 1}, outcome: "blocked", requests: [],
      states: $states}]}).compress
  let result ← one #["replay", "--coverage", "--exact", policy, mapping, path]
  let second ← get result "branchCoverage.participants.Second"
  expect second <| json% {covered: 0, total: 2}
  require ((← items second "rolledBack").size == 1) "one proposal should be rolled back"

/-- Replay a written bundle and return its failures. -/
private def bundle (dir : System.FilePath) (result : Json) (flags : String) : IO (Array Json) := do
  let manifest ← parse (← IO.FS.readFile (dir / "manifest.json"))
  same (← get manifest "cases") (← get result "repro.cases")
  same (← get manifest "redactedKeys") (← get result "repro.redactedKeys")
  let command ← string manifest "command"
  same command s!"vowfox replay{flags} model.fox mapping.json failures.jsonl"
  let again ← one ((command.splitOn " ").toArray.drop 1) 1 (cwd := dir)
  expect again <| json% {matched: 0, excluded: 0}
  let failed ← (← items again "reasons").mapM (·.getObjValAs? Nat "event" |> IO.ofExcept)
  let kept ← (← items manifest "cases").mapM fun row => return (← items row "keptEvents").size
  require (failed.toList.mergeSort == kept.toList.mergeSort)
    s!"failures at events {failed}, bundles keep {kept}"
  (← lines (dir / "failures.jsonl")).toArray.mapM parse

private def onlyCase (dir : System.FilePath) (result : Json) (flags : String) : IO Json := do
  let failures ← bundle dir result flags
  let #[failure] := failures
    | throw <| IO.userError s!"expected one failure, got {failures.size}"
  return failure

private def differs (json : Json) (path : String) (values : List Json) : IO Unit := do
  let value ← get json path
  require (!values.contains value) s!"{path} was not redacted: {value.compress}"

private def repro : IO Unit := IO.FS.withTempDir fun dir => do
  let out := dir / "invoices"
  let source := "docs/examples/replay/invoices.fox"
  let mapping := "docs/examples/replay/invoices.json"
  let invoices := "docs/examples/replay/invoices.jsonl"
  let args := #["replay", "--strict", "--repro", out.toString, "--redact", source, mapping, invoices]
  let result ← one args 1
  let failures ← bundle out result " --strict"
  expect (.arr failures) <| json% [{weight: 14}, {weight: 3}]
  expect result <| json% {repro: {cases: [
    {originalLine: 3, oneMinimal: true, keptEvents: [1, 2]},
    {originalLine: 4, oneMinimal: true, keptEvents: [1, 2]}]}}
  for failure in failures do differs failure "key" ["ICG", "GCI"]
  require ((← IO.FS.readBinFile (out / "mapping.json")) == (← IO.FS.readBinFile mapping))
    "the bundle changed the mapping"
  IO.FS.writeFile (out / "manifest.json") "keep"
  discard <| one args 1
  require ((← IO.FS.readFile (out / "manifest.json")) == "keep") "a second run replaced the bundle"
  discard <| one #["replay", "--redact", source, mapping, invoices] 2
  discard <| one #["replay", "--repro", out.toString, "--out", dir.toString, source, mapping,
    invoices] 2
  let empty := dir / "empty"
  let log := s!"{dir}/log.jsonl"
  let recorded ← lines invoices
  IO.FS.writeFile log (recorded.headD "")
  let matching ← one #["replay", "--repro", empty.toString, source, mapping, log]
  require ((field? matching "repro").isNone) "a matching log needs no bundle"
  IO.FS.writeFile log (recorded.getLastD "" ++ "\n{")
  discard <| one #["replay", "--repro", empty.toString, source, mapping, log] 1
  require (!(← empty.pathExists)) "a malformed log left a bundle behind"

private def reproRetries : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let args (out : System.FilePath) := #["replay", "--repro", out.toString, "--redact",
    "docs/examples/replay/orders.fox", "docs/examples/replay/orders.json", log]
  let [_, order] ← lines "docs/examples/replay/orders.jsonl"
    | throw <| IO.userError "orders.jsonl should have two cases"
  let order ← parse order
  let #[first, second] ← items order "events"
    | throw <| IO.userError "the second order should have two events"
  let paid := first.mergeObj <| json% {delivery: "K1_1"}
  let retry := paid.mergeObj <| json% {requests: []}
  let last := second.mergeObj <| json% {atMs: 2}
  IO.FS.writeFile log (order.mergeObj <| json% {events: [$paid, $retry, $second, $last]}).compress
  let out := dir / "orders"
  let result ← one (args out) 1
  expect result <| json% {repro: {cases: [
    {originalEvent: 3, keptEvents: [1, 3], oneMinimal: true}]}}
  let failure ← onlyCase out result ""
  let #[a, b] ← items failure "events"
    | throw <| IO.userError s!"expected two events in {failure.compress}"
  differs failure "key" ["O2", "K1_1"]
  same (← get a "fields.order") (← get failure "key")
  same (← get a "fields") (← get a "requests.0.fields")
  differs a "delivery" ["K1_1", "c", ← get b "delivery"]
  -- A duplicate that issued work must still be a duplicate after trimming.
  IO.FS.writeFile log (order.mergeObj <| json% {events: [$paid, $paid]}).compress
  let out := dir / "duplicates"
  let failure ← onlyCase out (← one (args out) 1) ""
  same (← get failure "events.0.delivery") (← get failure "events.1.delivery")

private def reproTimers : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "timeout"
  let [_, _, silence, _] ← lines "docs/examples/replay/handoff.jsonl"
    | throw <| IO.userError "handoff.jsonl should have four cases"
  IO.FS.writeFile log (← swap silence "[{\"port\":\"Human.Assign\"}]" "[]")
  let result ← one #["replay", "--exact", "--repro", out.toString, "docs/examples/handoff.fox",
    "docs/examples/replay/handoff.json", log] 1
  expect (← onlyCase out result " --exact") <| json% {
    key: "silence", events: [{atMs: 0}, {atMs: 300001}]}

private def reproReceipts : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "journal"
  IO.FS.writeFile log <| ← swap (← IO.FS.readFile "docs/examples/replay/printing.jsonl")
    "\"outcome\":\"reject Duplicate\"" "\"outcome\":\"Printing\""
  let result ← one #["replay", "--exact", "--repro", out.toString, "--redact",
    "docs/examples/printing.fox", "docs/examples/replay/printing.json", log] 1
  let failure ← onlyCase out result " --exact"
  let #[start, count, fix, duplicate] ← items failure "events"
    | throw <| IO.userError s!"expected four events in {failure.compress}"
  same (← get start "fields.job") (← get failure "key")
  same (← get count "id") (← get fix "fields.receipt")
  differs count "id" ["a"]
  same (← get fix "id") (← get duplicate "id")
  same (← get fix "fields.actor") "Press"

private def reproBudget : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "bundle"
  let opened := json% {name: "opened", atMs: 0, fields: {limit: 500}, requests: []}
  let reserved := (Array.range 150).map fun index => json% {
    name: "reserved", atMs: $(index + 1), fields: {units: 1}, outcome: "Draft", requests: []}
  let published := json% {name: "published", atMs: 151, requests: []}
  let events := #[opened] ++ reserved ++ #[published]
  IO.FS.writeFile log (json% {key: "z", events: $events}).compress
  let result ← one #["replay", "--exact", "--repro", out.toString, "docs/examples/budget.fox",
    "docs/examples/replay/budget.json", log] 1
  expect result <| json% {repro: {cases: [{attempts: 128, oneMinimal: false}]}}
  same (← get (← onlyCase out result " --exact") "events") (.arr events)

private def reproRefund : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "bundle"
  let recorded ← lines "docs/examples/replay/fulfillment.jsonl"
  let some row := recorded.find? (·.startsWith "{\"key\":\"B\",")
    | throw <| IO.userError "fulfillment.jsonl has no order B"
  IO.FS.writeFile log <| ← swap row
    "\"port\":\"Payments.Refund\",\"fields\":{\"order\":\"B\",\"amount\":19.99}"
    "\"port\":\"Payments.Refund\",\"fields\":{\"order\":\"B\",\"amount\":19.98}"
  let result ← one #["replay", "--exact", "--repro", out.toString, "--redact",
    "docs/examples/replay/fulfillment.fox", "docs/examples/replay/fulfillment.json", log] 1
  expect result <| json% {repro: {cases: [{keptEvents: [1, 2, 4, 5]}]}}
  let events ← items (← onlyCase out result " --exact") "events"
  let #[paid, _, _, refund] := events
    | throw <| IO.userError s!"expected four events, got {events.size}"
  same (← get paid "fields.amount") <| json% 19.99
  same (← get refund "requests.0.fields.amount") <| json% 19.98

private def flowRepro (old new cause : String) (kept : List Nat) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let log := s!"{dir}/log.jsonl"
    let out := dir / "bundle"
    IO.FS.writeFile log (← swap (← IO.FS.readFile "docs/examples/replay/dispatch.jsonl") old new)
    let result ← one #["replay", "--exact", "--coverage", "--repro", out.toString, "--redact",
      "docs/examples/dispatch/flow.fox", "docs/examples/replay/dispatch.json", log] 1
    contains (← string result "reasons.0.message") cause
    expect result <| json% {branchCoverage: {covered: 0}, repro: {cases: [{keptEvents: $kept}]}}
    let dependencies := (← out.readDir).filter fun file =>
      file.fileName.startsWith "dependency" && file.fileName.endsWith ".fox"
    require (dependencies.size == 3) s!"expected 3 dependencies, got {dependencies.size}"
    let failure ← onlyCase out result " --exact"
    expect failure <| json% {cases: 2}
    differs failure "events.0.fields.parcel" ["A", "B"]

/-- A participant inside an inner flow keeps its full name in the log and in the bundle. -/
private def nestedRepro : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "bundle"
  IO.FS.writeFile log (← swap (← IO.FS.readFile "docs/examples/replay/release.jsonl")
    "\"Text.Legal\":\"Signed\",\"Images.Editorial\":\"Pending\""
    "\"Text.Legal\":\"Signed\",\"Images.Editorial\":\"fresh\"")
  let result ← one #["replay", "--exact", "--repro", out.toString, "--redact",
    "docs/examples/review/release.fox", "docs/examples/replay/release.json", log] 1
  contains (← string result "reasons.0.message") "Images.Editorial"
  expect result <| json% {repro: {cases: [{keptEvents: [1, 3, 4]}]}}
  let failure ← onlyCase out result " --exact"
  differs failure "events.0.fields.document" ["R7"]

private def pending (session outcome : String) (delay : Nat) : String :=
  (json% {case: 1, afterMs: $delay, name: "pending", fields: {session: $session},
    outcome: $outcome, states: {Cart: "Held"}, requests: []}).compress

private def checkoutRepro : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/log.jsonl"
  let out := dir / "checkout"
  let flow ← before (← IO.FS.readFile "docs/examples/advanced/checkout.fox") "  check"
  let policy := s!"{dir}/checkout.fox"
  IO.FS.writeFile policy
    (flow ++ "  accept Cart.Checkout.Pending\n  check possible(Cart.Review)\n}")
  IO.FS.writeFile (dir / "stripe.fox") (← IO.FS.readFile "docs/examples/advanced/stripe.fox")
  let mapping ← parse (← IO.FS.readFile "docs/examples/replay/checkout.json")
  let events := (← items mapping "events").push <|
    json% {label: "pending", port: "Cart.Checkout.Pending"}
  let map := s!"{dir}/map.json"
  IO.FS.writeFile map (mapping.mergeObj <| json% {events: $events}).compress
  let [_, expired] ← lines "docs/examples/replay/checkout.jsonl"
    | throw <| IO.userError "checkout.jsonl should have two cases"
  -- Pending keeps the timer running. The second pending event has the wrong session, so its delay
  -- must not be added.
  let delayed ← swap expired "{\"case\":1,\"afterMs\":1800001"
    s!"{pending "S2" "commit" 600001},{pending "S1" "blocked" 900001},\{\"case\":1,\"afterMs\":1200000"
  IO.FS.writeFile log (← swap delayed "\"Cart\":\"Review\"" "\"Cart\":\"Shipping\"")
  let result ← one #["replay", "--exact", "--repro", out.toString, "--redact", policy, map, log] 1
  expect result <| json% {repro: {cases: [{keptEvents: [1, 4, 5]}]}}
  let failure ← onlyCase out result " --exact"
  expect failure <| json% {events: [{afterMs: 0}, {afterMs: 1800001}, {afterMs: 0}]}
  let amounts := (← IO.FS.readFile (out / "failures.jsonl")).splitOn "42.00"
  require (amounts.length == 4) s!"expected three amounts of 42.00, got {amounts.length - 1}"
  same (← get failure "events.0.fields.session") (← get failure "events.2.requests.0.fields.session")

private def exactReplay (file name : String) (count : Nat) : IO Unit := do
  let result ← one #["replay", "--exact", file, s!"docs/examples/replay/{name}.json",
    s!"docs/examples/replay/{name}.jsonl"]
  expect result <| json% {matched: $count, excluded: 0}

private def incompleteProcess : IO Unit := IO.FS.withTempDir fun dir => do
  let mapping := s!"{dir}/map.json"
  let log := s!"{dir}/events.jsonl"
  let args := #["replay", "--exact", limit, mapping, log]
  let recorded ← IO.FS.readFile "docs/examples/replay/limit.json"
  let original ← IO.FS.readFile "docs/examples/replay/limit.jsonl"
  IO.FS.writeFile mapping recorded
  IO.FS.writeFile log ""
  expect (← one args 3) <| json% {status: "inconclusive"}
  IO.FS.writeFile log (← swap original "\"outcome\":\"Auto\",\"requests\":[]" "\"outcome\":\"Auto\"")
  discard <| one args 1
  IO.FS.writeFile log (← swap original ",\"outcome\":\"Auto\"" "")
  discard <| one args 1
  IO.FS.writeFile log (← swap original "\"Auto\"" "\"Review\"")
  expect (← one args 1) <| json% {disagreed: 1}
  IO.FS.writeFile mapping (← swap recorded "recorded" "commit")
  IO.FS.writeFile log original
  discard <| one args 1

private def incompleteFlow : IO Unit := IO.FS.withTempDir fun dir => do
  let log := s!"{dir}/events.jsonl"
  let files := #["docs/examples/dispatch/flow.fox", "docs/examples/replay/dispatch.json", log]
  let exact := #["replay", "--exact"] ++ files
  let original ← IO.FS.readFile "docs/examples/replay/dispatch.jsonl"
  let secondBuy := "{\"case\":2,\"afterMs\":0,\"name\":\"buy\",\"fields\":{\"parcel\":\"B\"},\"outcome\":\"blocked\""
  let withoutRequests ← swap original s!",\"requests\":[]},{secondBuy}" s!"},{secondBuy}"
  IO.FS.writeFile log <| ← swap withoutRequests ",\"states\":{\"Sale\":\"fresh\",\"Pack\":\"fresh\"}" ""
  expect (← one (#["replay"] ++ files)) <| json% {
    status: "partial", missingRequests: 1, incompleteEvents: 2}
  discard <| one exact 1
  let silent ← swap original
    "[{\"port\":\"Pack.Transport.Collect\",\"fields\":{\"parcel\":\"B\"}}]" "[]"
  IO.FS.writeFile log silent
  let result ← one exact 1
  expect result <| json% {reasons: [{logLine: 1, event: 6}]}
  require (!(← items result "reasons.0.trace").isEmpty) "the disagreement has no trace"
  let states := ",\"states\":{\"Sale\":\"Confirmed\",\"Pack\":\"Waiting\"},\"requests\":[]}"
  IO.FS.writeFile log (← swap silent s!"{states},{secondBuy}" s!",\"requests\":[]},{secondBuy}")
  discard <| one exact 1

private def certificate : IO Unit := IO.FS.withTempDir fun dir => do
  expect (← one #["prove", "--out", dir.toString, limit])
    <| json% {status: "proved", certified: true}
  expect (← one #["verify", limit, s!"{dir}/Shop_Limit.lean"]) <| json% {certified: true}
  let packed ← one #["pack", limit, "--proof", s!"{dir}/Shop_Limit.lean"]
  expect packed <| json% {sourceCertified: true, certified: false}
  let simple ← one #["pack", limit]
  same (← get packed "plan") (← get simple "plan")
  let plan := dir / "test.turn"
  let bytes ← vowfox #["pack",limit]
  IO.FS.writeFile plan bytes
  expect (← one #["pack",limit,"--against",plan.toString,"--proof",s!"{dir}/Shop_Limit.lean"])
    <| json% {status: "matched", comparison: "bytes", sourceCertified: true, certified: false}
  IO.FS.writeFile plan (" " ++ bytes)
  let err ← diagnostic (← one #["pack",limit,"--against",plan.toString] 1)
  contains err.compress "differs from the checked source"
  let original := dir / "Shop_Limit.lean"
  let previous ← IO.FS.readFile original
  let recover := dir / "new"
  let args := #["recertify","--out",recover.toString,limit,original.toString]
  -- A non-canonical proof with intact input and solver data is eligible
  -- for a fresh proof. Ordinary verification must reject the modified file.
  IO.FS.writeFile original (previous ++ "\n#check UnknownDeclaration\n")
  discard <| one #["verify",limit,original.toString] 1
  expect (← one args) <| json% {certified: true, oldProofVerified: false}
  require ((← IO.FS.readFile (recover / "Shop_Limit.lean")) == previous) "unexpected recertified proof"
  let edited := dir / "edited.fox"
  IO.FS.writeFile edited ((← IO.FS.readFile limit) ++ "\n")
  contains (← diagnostic (← one (args.set! 3 edited.toString) 1)).compress "saved inputs"
  IO.FS.writeFile original "altered"
  discard <| one #["pack",limit,"--proof",s!"{dir}/Shop_Limit.lean"] 1

private def plans : IO Unit := do
  expect (← one #["pack","docs/examples/handoff.fox"]) <| json% {
    sourceCertified: false, certified: false,
    plan: {format: "vowfox.turn/4", dependencies: []}}
  for file in ["printing.fox","dispatch/flow.fox"] do
    let bundle ← one #["pack","docs/examples/" ++ file]
    expect bundle <| json% {plan: {format: "vowfox.turn/4"}}
    same (← get (← get bundle "plan") "source") (Lean.toJson (← IO.FS.readFile ("docs/examples/" ++ file)))
  for file in ["credit.fox","dispatch/types.fox"] do
    let failed ← one #["pack","docs/examples/" ++ file] 1
    require (failed.getObjVal? "plan").toOption.isNone "an unsupported export returned a plan"
  for target in ["python", "scala", "rust", "all"] do
    let message ← diagnostic (← one #["generate","--target",target,"--out","unused",limit] 1)
    contains message.compress "standalone targets retired"
  let nested := fun (n : Nat) => "module Test.Height
key Ticket
type Grade = Int[0..100]
source Desk = Ask(amount: Grade)
process One by Ticket {
  state Open(amount: Grade)
  start Desk.Ask(amount) -> Open(amount = amount" ++ String.join (List.replicate n " + 0") ++ ")
  otherwise reject Closed
}
contracts complete otherwise reject Closed
contract Accept {
  in fresh on Desk.Ask must commit Open(amount = event.amount) requests exactly []
}"
  discard <| one #["pack","-"] 0 (nested 118)
  discard <| one #["pack","-"] 0 (nested 119)

def agents : List Case := [
  ("errors", errors),
  ("scan", scan),
  ("numeric limit", numericLimit),
  ("numeric constraints", numericConstraints),
  ("payload budget", payloadBudget),
  ("key budget", keyBudget),
  ("configuration budget", configurationBudget),
  ("clock budget", clockBudget),
  ("assertion budget", assertionBudget),
  ("shared line", sharedLine),
  ("diff", diff),
  ("contract comparison", contracts),
  ("turns", turns),
  ("typed decision errors", requestErrors),
  ("batches and explanations", batches),
  ("checked deployment plans", plans),
  ("exported refund cases", exported "docs/examples/refund.fox"),
  ("exported deadline cases", exported "docs/examples/deadline.fox"),
  ("exported undo cases", exported "docs/examples/budget.fox"),
  ("exported decimal cases", exported "docs/examples/replay/fulfillment.fox"),
  ("exported conditional values", exported "tests/cases/shipping.fox"),
  ("cases around a limit", limits "tests/cases/shipping.fox" "fresh on Cart.Checkout limits"
    "event.fields.total" (json% [4999, 5000, 5001])),
  ("cases around a limit between two people", limits "tests/cases/signing.fox"
    "Waiting on Desk.Sign limits" "fields.total" (json% [100, 100, 49, 50, 51])),
  ("cases around a rounding", limits "tests/cases/rounding.fox" "fresh on Checkout.Charge limits"
    "event.fields.amount" (json% ["999.99", "999.99", "999.99", "6.33", "7.00", "3.67", "3.00", "5.00", "5.67",
      "4.00", "4.33", "9.31", "10.00", "0.69", "0.00"])),
  ("cases around two roundings", limits "tests/cases/rounding.fox" "fresh on Checkout.Split limits"
    "event.fields.amount" (json% ["999.99", "999.99", "999.99", "0.05", "0.06", "0.04"])),
  ("cases around a rounding inside another", limits "tests/cases/rounding.fox" "fresh on Checkout.Tax limits"
    "event.fields.amount" (json% ["123.99", "116.99", "57.33", "50.00"])),
  ("committed cases", committedCases),
  ("branch origins", branchOrigins),
  ("wrong order", wrongOrder),
  ("branch coverage", branchCoverage),
  ("linked coverage", linkedCoverage),
  ("shared slot", sharedSlot),
  ("repro", repro),
  ("repro retries", reproRetries),
  ("repro timers", reproTimers),
  ("repro receipts", reproReceipts),
  ("repro budget", reproBudget),
  ("repro refund", reproRefund),
  ("flow repro on capacity", flowRepro
    "\"outcome\":\"blocked\",\"states\":{\"Sale\":\"fresh\"" "\"outcome\":\"commit\",\"states\":{\"Sale\":\"fresh\""
    "capacity Bench" [1, 2]),
  ("flow repro on a refusal", flowRepro
    "\"outcome\":\"blocked\",\"states\":{\"Sale\":\"Confirmed\""
    "\"outcome\":\"commit\",\"states\":{\"Sale\":\"Confirmed\"" "refusal WrongParcel" [1, 3]),
  ("nested flow repro", nestedRepro),
  ("checkout repro", checkoutRepro),
  ("exact replay of limit", exactReplay limit "limit" 3),
  ("exact replay of budget", exactReplay "docs/examples/budget.fox" "budget" 1),
  ("exact replay of printing", exactReplay "docs/examples/printing.fox" "printing" 1),
  ("exact replay of handoff", exactReplay "docs/examples/handoff.fox" "handoff" 4),
  ("exact replay of fulfillment",
    exactReplay "docs/examples/replay/fulfillment.fox" "fulfillment" 9),
  ("exact replay of dispatch", exactReplay "docs/examples/dispatch/flow.fox" "dispatch" 1),
  ("exact replay of release", exactReplay "docs/examples/review/release.fox" "release" 1),
  ("exact replay of checkout", exactReplay "docs/examples/advanced/checkout.fox" "checkout" 2),
  ("incomplete process log", incompleteProcess),
  ("incomplete flow log", incompleteFlow),
  ("certificate", certificate)
]

end CLITests

def main : IO UInt32 := CLITests.runCases (pure CLITests.agents)
