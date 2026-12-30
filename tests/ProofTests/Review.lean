import Fox.Application.Flow
import Fox.Check.Artifacts
import Fox.Flow.Review

open Fox

private def mixed := "module Demo key K type Score = Int[0..3]
source Desk = Open(n: Score)
process P by K {
  state A(n: Score)
  start Desk.Open(n) -> A(n)
  otherwise reject Bad }
contract Exact { in fresh on Desk.Open when event.n == 0 must commit A(n = event.n) requests exactly [] }
contract Weak { in fresh on Desk.Open when event.n < 2 must commit to A requests any }"

private def assertReview (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw <| IO.userError ("review regression, " ++ why)

private def containsAll (doc : String) (items : List String) : IO Unit := do
  for s in items do assertReview (doc.contains s) ("missing " ++ s)

private def expectStatus (run : IO Unit) (status : String) (items : List String) : IO Unit := do
  try run
  catch err =>
    let msg := err.toString
    assertReview (Review.failureStatus msg == status) ("wrong classification for " ++ msg)
    containsAll msg items
    return
  throw <| IO.userError ("review regression, expected " ++ status)

private def viewExample (dir : System.FilePath) (name : String) : IO String := do
  let src ← IO.FS.readFile s!"docs/examples/{name}.fox"
  let r ← analyzeSnapshot (← loadSnapshot "docs/examples" src)
  r.write dir false
  IO.FS.readFile (dir / (r.program.name.replace "." "_" ++ ".review.md"))

private def expectDiagnostic (run : IO Unit) (items : List String) : IO Unit := do
  try run
  catch err =>
    let msg := err.toString
    containsAll msg items
    assertReview (!msg.contains "state_" && !msg.contains "event_") "raw solver field in diagnostic"
    return
  throw <| IO.userError "expected a diagnostic"

private def diagnosticTests (r : Report) : IO Unit := do
  let short := r.result "demo.fox" false false
  containsAll short ["partial  demo.fox", "0/2 routes fully covered", "warning:", "on 1 route", "on 2 routes"]
  assertReview (!short.contains "witnesses") "verbose details in default output"
  containsAll (r.result "demo.fox" true true) ["partial proof  demo.fox", "Z3:", "Lean checked"]
  let check := fun (src : String) => Diagnostic.withSource "demo.fox" src do
    discard <| analyzeSnapshot ⟨src,[]⟩ "demo.fox"
  assertReview (!r.coverageIssues.isEmpty) "partial decision accepted"
  for name in ["limit","handoff","billing","approvals"] do
    let report ← analyze (← readSource s!"docs/examples/{name}.fox")
    assertReview report.coverageIssues.isEmpty s!"missing protection in {name}"
  let bill ← readSource "docs/examples/billing.fox"
  expectDiagnostic (check (bill.replace "emit Ledger.Post(id, amount)" "emit Ledger.Post(id = id, amount = 100)"))
    ["FirstInvoice","AnotherInvoice","error[contract]"]
  let votes ← readSource "docs/examples/approvals.fox"
  expectDiagnostic (check (votes.replace "-> Voting(roster = state.roster, votes = insert(state.votes, who))"
    "-> Approved emit Decisions.Approve")) ["FirstVote","error[contract]"]
  let shared ← readSource "docs/examples/shared.fox"
  let timed := (shared.splitOn "  check").head!
  let failFlow := fun src => discard <| Flow.analyzeFile "docs/examples" src "flow.fox"
  expectDiagnostic (failFlow (timed ++ "  check 1000000 cases always(not deadlock) }"))
    ["1000000 cases checked with 2 slots","step 1:","step 8:", "+300001 ms","Queued(ticket = \"a\")"]
  expectDiagnostic (failFlow (timed ++ "  offer A.Agent.Failed(ticket = \"a\", attempt = 1) }"))
    ["capacity blocks expiry","step 1:", "blocked:", "+10001 ms"]
  for (claim,reason) in [("AF(finished)", "deadlock: no further batch can commit"),
      ("AU(not B.Trying, finished)", "condition fails before the goal"),
      ("AX(A.Trying)", "B.Trying"), ("not EX(B.Trying)", "B.Trying")] do
    expectDiagnostic (failFlow (timed ++ "  check " ++ claim ++ " }")) ["step 1:",reason]
  let reviews ← readSource "docs/examples/reviews.fox"
  expectDiagnostic (failFlow ((reviews.splitOn "  check").head! ++
    "  check 2 cases always(not (A.WaitingForHuman[1] and B.WaitingForAI[2])) }"))
    ["step 3:", "+300001 ms", "A.WaitingForHuman","B.WaitingForAI"]
  let price ← IO.FS.readFile "docs/examples/rates/before.fox"
  expectDiagnostic (check (price.replace "price >= 100.00 ->" "price > 100.00 ->"))
    ["LargeOrder","Cart.Submit(price = 100.00, tier = Regular)",
      "expected: Priced(lane = Priority, price = 100.00)", "found: Priced(lane = Standard, price = 100.00)"]
  let member ← IO.FS.readFile "docs/examples/membership.fox"
  expectDiagnostic (check (member.replace "Paid -> Account(level = Plus) emit Billing.Start"
    "Paid -> Account(level = Plus)"))
    ["PaidAccess", "Desk.Open(plan = Paid)", "needs to emit `Billing.Start`"]
  expectDiagnostic (check (mixed ++ "\ncontracts complete"))
    ["error[coverage]", "no contract covers this input", "part of the decision unspecified"]
  expectDiagnostic (check (mixed ++ "\nexample WrongScore { Desk.Open(n = 0) -> A(n = 1) }"))
    ["error[example]", "WrongScore", "expected: A(n = 1)", "found: A(n = 0)"]
  expectDiagnostic (check (mixed ++ "\nexample Open { // }\n"))
    ["error[syntax]", "missing `}`", "demo.fox:9:14", "^ opened here"]
  let shop ← IO.FS.readFile "docs/examples/refund.fox"
  expectDiagnostic (check (shop.replace "when amount < limit" "when amount <= limit"))
    ["error[contract]", "RequireReview", "--> demo.fox:16:7", "when amount <= limit",
     "expected: Review(", "found: Requested, request Refunds.Pay(", "demo.fox:35", "equality"]
  expectDiagnostic (check (shop.replace "else -> Review" "when amount <= limit -> Review"))
    ["error[guard]: no rule matches", "more than one rule", "line 16:", "line 17:"]
  expectDiagnostic (check (shop.replace "when amount < limit" "when lost < limit"))
    ["error[input]: unknown `lost`", "--> demo.fox:16:12", "^^^^"]
  let fees ← IO.FS.readFile "docs/examples/fees.fox"
  let posting := fun (fee : String) => check (fees.replace "fee = round_down(amount * 3 / 100)" s!"fee = {fee}")
  posting "round_down(((amount * 3) / 100))"
  for fee in ["amount * 3 / 100", "round_down(amount * 3)", "round_down(amount / 3 / 2)",
      "round_down(amount / 3 + 1.00)", "round_down(amount) / 3"] do
    expectDiagnostic (posting fee) ["error[input]: a division needs a rounding, and it goes last", "demo.fox:11"]
  expectDiagnostic (posting "round_down(amount * 3 / 0)") ["error[input]: division by zero", "demo.fox:11"]
  expectDiagnostic (posting "round_down(amount / amount)") ["error[syntax]: unexpected `amount`", "demo.fox:11"]
  expectDiagnostic (posting "round_up(amount * 3 / 100)")
    ["error[contract]", "ThreePercent", "Charge(amount = 0.33)", "fee = 0.00", "fee = 0.01"]
  let support ← IO.FS.readFile "docs/examples/support.fox"
  expectDiagnostic (check (support.replace "after 5min -> WaitingForHuman emit ReviewQueue.Assign(ticket)"
      "after 5min -> WaitingForHuman"))
    ["error[contract]", "EscalateOnTimeout", "demo.fox:22:5", "after 5min", "emit `ReviewQueue.Assign`"]
  let handoff ← IO.FS.readFile "docs/examples/handoff.fox"
  expectDiagnostic (check (handoff.replace "after 5min -> Queued emit Human.Assign" "after 3d -> Queued"
      |>.replace "after 5min" "after 3d"))
    ["error[contract]", "Timeout", "demo.fox:13:5", "input: Waiting + after 3d"]
  expectDiagnostic (check (support.replace "assuming timers, Human.Answered" "assuming timers"))
    ["error[progress]", "wait forever", "progress Resolve", "step 1: fresh", "step 2:", "Agent.Unsure"]
  let delivery ← IO.FS.readFile "docs/examples/delivery.fox"
  expectDiagnostic (check (delivery.replace "event.now > due" "event.now >= due"))
    ["error[commitment]", "Deliver", "event.now > state.due"]
  let printing ← IO.FS.readFile "docs/examples/printing.fox"
  expectDiagnostic (check (printing.replace "always state.left <= state.total"
      "always state.left <= state.total and state.left <= 99998"))
    ["error[invariant]", "CountedCopies", "error[journal]", "change: reverse", "after: Printing("]
  let dispatch ← IO.FS.readFile "docs/examples/dispatch/flow.fox"
  expectDiagnostic (discard <| Flow.analyzeFile "docs/examples/dispatch"
      (dispatch.replace "capacity Bench 1" "capacity Bench 2") "flow.fox")
    ["error[flow]", "2 cases", "flow.fox:14:3", "step 1:", "step 2:", "Pack.Waiting"]
  IO.println "Source diagnostics, contract coverage and reachable paths OK"

private def reachabilityTests : IO Unit := do
  let src := "module Test.Review key Ticket type Score = Int[0..1]
    source Desk = Open | Approve
    process P by Ticket {
      state Waiting(n: Score) | Review | Done
      start Desk.Open -> Waiting(n = 0)
      in Waiting { on Desk.Approve { when state.n > 0 -> Review else -> reject No } }
      in Review { on Desk.Approve -> Done }
      otherwise reject Bad }
    contract Finish { in Review on Desk.Approve must commit Done requests exactly [] }"
  let r ← analyze src
  containsAll (r.result "test.fox" false false)
    ["unreachable from fresh, state Review","branch 1 of Waiting / Desk.Approve",
     "contract Finish","no ordinary decision or expiry can commit"]
  let limited ← Reachability.inspect r.program 0
  let warnings := String.intercalate " " limited.warnings
  containsAll warnings ["reachability inconclusive"]
  assertReview (!warnings.contains "unreachable") "budget exhaustion reported as unreachable"
  let live ← analyze (src.replace "start Desk.Open -> Waiting(n = 0)" "start Desk.Open -> Waiting(n = 1)")
  let msg := live.result "test.fox" false false
  assertReview (!msg.contains "unreachable from fresh, state" && !msg.contains "contract Finish")
    "discarded reachable state or contract"
  assertReview (live.reachability.terminals == ["Done"]) "terminal detection"

  -- Both branches save the same symbolic record. Eliminating the old
  -- event field must preserve its constraint on the saved score.
  let split ← analyze "module Partition key Ticket type Score = Int[0..1]
    source Desk = Open(n: Score) | Choose(v: Score) | Finish
    process P by Ticket {
      state Start(n: Score) | Waiting(n: Score) | Zero | One
      start Desk.Open(n) -> Start(n)
      in Start(n) {
        on Desk.Choose(v) {
          require v == n else -> reject Wrong
          when v == 0 -> Waiting(n)
          else -> Waiting(n)
        }
      }
      in Waiting(n) { on Desk.Finish when n == 0 -> Zero else -> One }
      otherwise reject Bad }"
  assertReview (split.reachability.warnings.isEmpty && split.reachability.terminals == ["Zero","One"])
    "merged branches with different constraints on a saved field"

private def publicationTests : IO Unit := IO.FS.withTempDir fun dir => do
  let src := dir / "test.fox"
  IO.FS.writeFile (dir / "Other.lean") "unrelated"
  let files := ["Demo.lean","Demo.smt2","Demo.review.md"]
  Artifacts.update dir src false fun tmp =>
    files.forM fun f => IO.FS.writeFile (tmp / f) "first"
  let rebuild := fun (tmp : System.FilePath) => do
    IO.FS.writeFile (tmp / "Demo.lean") "first"
    return "Demo.lean"
  Artifacts.verify (dir / "Demo.lean") rebuild
  let mismatch ← try
    Artifacts.verify (dir / "Demo.lean") fun tmp => do
      IO.FS.writeFile (tmp / "Demo.lean") "changed import"
      return "Demo.lean"
    pure false
  catch e => pure (e.toString.contains "stale or changed artifact")
  assertReview mismatch "validated stale evidence"
  let failed ← try
    Artifacts.update dir src false fun tmp => do
      IO.FS.writeFile (tmp / "Demo.lean") "broken"
      throw (IO.userError "failed")
    pure false
  catch _ => pure true
  assertReview failed "bad proof succeeded"
  for f in files do assertReview (!(← (dir / f).pathExists)) ("stale " ++ f)
  assertReview ((← IO.FS.readFile (dir / "Other.lean")) == "unrelated") "removed unrelated output"

-- An extra diagnostic can reuse a local theorem even with a different label.
-- The occurrence, polarity and supplied witness must all survive generation.
private def reuseTests (r : Report) : IO Unit := IO.FS.withTempDir fun dir => do
  let first := r.findings[0]!
  let probe := {first with query := {first.query with label := "duplicate probe"}}
  let cert := fun f => Proof.generate r.snapshot r.program r.findings none #[f]
  let output := cert probe
  let decl := s!"-- duplicate probe\ntheorem vc{r.findings.size} : Query.Valid "
  containsAll output [decl]
  containsAll (output.splitOn decl).getLast! ["  exact vc0\n"]
  let path := dir / "Reuse.lean"
  IO.FS.writeFile path output
  kernelCheck path
  let reject := fun f => do
    IO.FS.writeFile path (cert f)
    expectStatus (kernelCheck path) "inconclusive" ["Lean did not certify"]
  reject {probe with sat := false}
  let some f := r.findings.find? (fun f => f.sat && !f.values.isEmpty)
    | throw <| IO.userError "missing bounded witness for reuse test"
  -- Mixed has only one integer field with domain [0..3].
  reject {f with values := f.values.map (fun v => (v.1, 4))}

def reviewTests : IO Unit := IO.FS.withTempDir fun dir => do
  reachabilityTests
  publicationTests
  let r ← analyze mixed
  diagnosticTests r
  reuseTests r
  assertReview (r.gaps.length == 3) "conditional gaps"
  assertReview (r.findings.map Finding.query == obligations r.program) "review probes leaked into evidence"
  containsAll r.reviewSummary ["0/2 routes fully exact", "1 with partial", "2 with missing", "counts overlap"]
  r.write dir false
  let report := dir / "Demo.review.md"
  let doc ← IO.FS.readFile report
  containsAll doc ["integer 0 through 3", "Exact L7, Weak (partial) L8", "partial | Weak", "process default L6",
    "event.n (Score) = 1", "commit A(n = 1)", "missing protection", "Demo.smt2"]
  let fresh := (doc.splitOn "\n").filter (·.startsWith "| fresh | Desk.Open |")
  assertReview (fresh.length == 3) "expected one exact, one partial and one uncovered row"
  assertReview (!doc.contains "Lean checked") "check implied a kernel proof"
  expectStatus (discard <| analyze (mixed.replace "A(n = event.n)" "A(n = 2)")) "failed"
    ["contract Exact", "counterexample", "reachability unchecked", "event.n (Score) = 0",
     "commit A(n = 0)", "handler L5", "Exact L7, Weak (partial) L8"]
  expectStatus (discard <| analyze (mixed.replace "A(n = event.n)" "A(n = event.missing)"))
    "rejected" ["missing"]
  expectStatus (discard <| analyze (mixed ++ "\ncontracts complete"))
    "failed" ["contract gap", "missing protection", "partial protection"]
  expectStatus (discard <| analyze (mixed ++ "\nexample WrongScore { Desk.Open(n = 0) -> A(n = 1) }"))
    "failed" ["example mismatch", "example WrongScore through L9"]
  -- A fabricated exclusion for a real coverage gap must fail kernel checking
  -- even when the ordinary proof obligations are all correct.
  let forged := {r with probes := r.probes.map fun (f : Finding) =>
    if f.query.label.endsWith "missing protection" then {f with sat := false, values := []} else f}
  assertReview (forged.probes.any fun f => !f.sat && f.query.label.endsWith "missing protection")
    "missing coverage probes in test"
  expectStatus (discard <| forged.writeProof dir) "inconclusive" ["Lean did not certify"]
  let truncated := {r with findings := r.findings.pop}
  expectStatus (truncated.write dir true) "inconclusive" ["Lean did not certify"]
  assertReview (!(← report.pathExists)) "stale report survived a failed proof"
  assertReview (!(← (dir / "Demo.lean").pathExists) && !(← (dir / "Demo.smt2").pathExists)) "stale proof or solver script"
  let factory ← viewExample dir "manufacturing"
  containsAll factory ["Awaiting | Supervisor.Release", "matching L", "NoDuplicateWork (partial)",
    "## Reachable covers", "fresh + Engineer.Issue", " + Supervisor.Release", "requests Machine.Queue"]
  let shop ← viewExample dir "refund"
  containsAll shop ["contract fallback", "process default", "0 with missing", "AtLimit",
    "Inspector.Passed | (state.amount < state.limit) |", "-> commit Review"]
  assertReview (!shop.contains "## Examples of uncovered inputs") "complete example reported a gap"
  let budget ← viewExample dir "budget"
  containsAll budget ["require L", "(reversible)", "ReserveExactly (partial)"]
  let support ← viewExample dir "support"
  containsAll support ["after 300000 ms", "expiry L", "ReviewQueue.Assign", "assuming timers, Human.Answered",
    "At most 1 request for ReviewQueue.Assign per case"]
  let src ← IO.FS.readFile "docs/examples/support.fox"
  expectStatus (discard <| analyze (src.replace "assuming timers, Human.Answered" "assuming timers"))
    "failed" ["indefinite silence", "reachable prefix from fresh", "fresh + Customer.Ask", "ReviewQueue.Assign"]
  let retry := ((← IO.FS.readFile "docs/examples/retry.fox").splitOn "contracts complete").head!
  expectStatus (discard <| analyze (retry.replace "attempt + 1" "attempt"))
    "failed" ["reused attempt", "reachable prefix from fresh", "Agent.Failed", "after 10000 ms", "AI.Draft"]
  let flow ← Flow.analyze "docs/examples/dispatch" (← IO.FS.readFile "docs/examples/dispatch/flow.fox")
  let app ← IO.ofExcept (Application.emitFlow flow)
  let pair ← IO.ofExcept (Application.recoverFlow app)
  assertReview ((← Application.extractFile app none) == flow.source) "CLI selected the wrong reader"
  assertReview (pair == (flow.source,flow.files)) "changed flow snapshot"
  assertReview ((Application.recoverFlow (app.replace "Runtime.dispatch " "Runtime.other ")).toOption.isNone)
    "accepted an altered flow adapter"
  assertReview (app.contains "def start (n : Nat) : Option (Fox.Flow.Host.Runtime boundModel)")
    "generated flow bypassed the indexed runtime"
  -- Both historical formats carried the same array-based adapter.
  let originalHost := "
def start (n : Nat) : Option Fox.Flow.Population :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.initial boundModel n) else none
def available := Fox.Flow.Host.available boundModel
def dispatch := Fox.Flow.Host.dispatch boundModel
theorem dispatchStep {pop a b} (ok : dispatch pop a = .ok (some b)) :
    Fox.Flow.Host.Step boundModel pop b.population := Fox.Flow.Host.dispatch_step ok
"
  let inputs := (flow.source :: flow.files).map fun s => (Lean.toJson s).compress
  let quoted := "import Fox.Flow\n" ++ Flow.options ++ "\nnamespace App_Dispatch_Flow\nfox_flow\n" ++
    String.intercalate "\n" inputs ++ originalHost ++ "end App_Dispatch_Flow\n"
  let array := app.replace Application.FlowGenerate.adapter (originalHost ++ "
def startIndexed (n : Nat) : Option (Fox.Flow.Host.Runtime boundModel) :=
  if n ∈ Fox.Flow.sizes claims then some (Fox.Flow.Host.Runtime.start boundModel n) else none
")
  for earlier in [quoted,array] do
    assertReview ((← Application.extractFile earlier none) == flow.source) "lost an older flow library"
    let edited := earlier.replace "Host.dispatch " "Host.other "
    let accepted ← try
        discard <| Application.extractFile edited none
        pure true
      catch _ => pure false
    assertReview (!accepted) "accepted an edited array host"
  assertReview (!(app.contains "fox_flow") && !(app.contains "flow Dispatch {"))
    "generated flow still includes its input"
  let changed := app.replace ".capacity \"Bench\" 1" ".capacity \"Bench\" 2"
  let (readBack,_) ← IO.ofExcept (Extract.Flow.recover changed)
  assertReview (readBack == flow.source.replace "capacity Bench 1" "capacity Bench 2")
    "reader missed an executable capacity edit"
  let noNotes := (changed.splitOn "\n-- spacing ").head!
  let original := flow.source.replace "capacity Bench 1" "capacity Bench 2"
  let expected ← IO.ofExcept (Parser.tokens Parser.literals (original.splitOn "\n"))
  assertReview ((← IO.ofExcept (Extract.Flow.readModel noNotes)) == expected.map (·.value))
    "model reader needed source notes"
  let injected := app.replace "-- spacing [\"\"" "-- spacing [\"check deadlock\""
  assertReview ((Extract.Flow.recover injected).toOption.isNone) "spacing inserted a rule"
  let tampered := app.replace "private def worker_" "def worker_"
  assertReview ((Application.recoverFlow tampered).toOption.isNone) "accepted altered participant code"
  let file := dir / "App_Dispatch_Flow.lean"
  IO.FS.writeFile file app
  let proof := dir / "App_Dispatch_Flow.proof.lean"
  IO.FS.writeFile proof (flow.certificate (some ("App_Dispatch_Flow",app)))
  kernelCheck proof
  -- Even a matching companion file and library snapshot cannot change
  -- which capacity the certificate must establish from the Fox input.
  IO.FS.writeFile file changed
  IO.FS.writeFile proof (flow.certificate (some ("App_Dispatch_Flow",changed)))
  expectStatus (kernelCheck proof) "inconclusive" ["Fox.Flow.bindTrees parsed","modelData boundModel"]
  let rich := (flow.source.replace "capacity Bench 1" "// comment π\n  avoid Pack.Ready and Pack.Waiting\n  capacity Bench 1").replace
    "check possible(Pack.Waiting)" "check 1 cases EU(not finished[1], (Pack.Waiting[1] or EX(Pack.Ready)))"
  let typed ← IO.ofExcept (Application.FlowGenerate.render rich flow.files)
  assertReview ((← IO.ofExcept (Extract.Flow.recover typed)).1 == rich) "lost source layout or CTL operator"
  for (home,name) in [("docs/examples","shared"),("docs/examples","recount"),
      ("docs/examples","reservations"),("docs/examples/review","release")] do
    let src ← IO.FS.readFile s!"{home}/{name}.fox"
    let v ← Flow.analyze home src
    let code ← IO.ofExcept (Application.emitFlow v)
    assertReview ((← IO.ofExcept (Extract.Flow.recover code)) == (src,v.files)) "changed worker or offer"
  flow.writeReviewed dir false
  let view ← IO.FS.readFile (dir / "Dispatch-Flow.review.md")
  containsAll view ["Population 2", "no fairness", "accept Sale.Store.Purchase", "Shipping_Pack.review.md",
    "6/6 routes fully exact", "2/2 routes fully exact", "Pack.Waiting", "fresh ->", "passed for population 2"]
  containsAll (← IO.FS.readFile (dir / "Shipping_Sale.review.md")) ["## Dependency Shipping.Types"]
  let release ← Flow.analyze "docs/examples/review" (← IO.FS.readFile "docs/examples/review/release.fox")
  release.writeReviewed dir false
  containsAll (← IO.FS.readFile (dir / "Release-Flow.review.md")) ["## Inner flows", "Images", "flow Publication {",
    "accept Images.Legal.Reviewer.Sign", "Not carried over from Publication: `possible (Legal.Pending)`"]
  IO.println "Review tables, replayed covers, counterexamples and scope OK"

def main : IO Unit := reviewTests
