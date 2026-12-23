import Fox.FlowReview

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
  let src ← IO.FS.readFile s!"examples/{name}.vow"
  let r ← analyzeSnapshot (← loadSnapshot "examples" src)
  r.write dir false
  IO.FS.readFile (dir / (r.program.name.replace "." "_" ++ ".review.md"))

def reviewTests : IO Unit := IO.FS.withTempDir fun dir => do
  let r ← analyze mixed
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
  let truncated := {r with findings := r.findings.pop}
  expectStatus (truncated.write dir true) "inconclusive" ["Lean did not certify"]
  assertReview (!(← report.pathExists)) "stale report survived a failed proof"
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
  let src ← IO.FS.readFile "examples/support.vow"
  expectStatus (discard <| analyze (src.replace "assuming timers, Human.Answered" "assuming timers"))
    "failed" ["indefinite silence", "reachable prefix from fresh", "fresh + Customer.Ask", "ReviewQueue.Assign"]
  let retry := ((← IO.FS.readFile "examples/retry.vow").splitOn "contracts complete").head!
  expectStatus (discard <| analyze (retry.replace "attempt + 1" "attempt"))
    "failed" ["reused attempt", "reachable prefix from fresh", "Agent.Failed", "after 10000 ms", "AI.Draft"]
  let flow ← Flow.analyze "examples/dispatch" (← IO.FS.readFile "examples/dispatch/flow.vow")
  flow.writeReviewed dir false
  let view ← IO.FS.readFile (dir / "Dispatch-Flow.review.md")
  containsAll view ["Population 2", "no fairness", "accept Sale.Store.Purchase", "Shipping_Pack.review.md",
    "no written contracts", "Pack.Waiting", "fresh ->", "passed for population 2"]
  containsAll (← IO.FS.readFile (dir / "Shipping_Sale.review.md")) ["## Dependency Shipping.Types"]
  IO.println "Review tables, replayed covers, counterexamples and scope OK"
