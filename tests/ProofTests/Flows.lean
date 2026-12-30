import TestSupport.Proof

open Fox TestSupport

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

def main : IO Unit := do
  flowTests
  flowHistoryTests
