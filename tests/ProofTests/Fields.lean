import Fox.Application
import Fox.Flow
import Fox.Migration
import Fox.Recorded

open Fox

private def expectField (p : Bool) (why : String) : IO Unit := do
  unless p do throw <| IO.userError why

private def problem (x : Check α) (word : String) : IO Unit := do
  let .error e := x | throw <| IO.userError s!"expected {word}"
  expectField (e.contains word) s!"expected {word}, got {e}"

private def booleanTests : IO Unit := do
  let src := "module Checks.Consent key Ticket
    source Desk = Open(allowed: Bool) | Confirm
    sink Audit = Saved(allowed: Bool)
    process Consent by Ticket {
      state Pending(allowed: Bool) | Accepted
      start Desk.Open(allowed as ok) -> Pending(allowed = ok) emit Audit.Saved(allowed = not ok)
      in Pending { on Desk.Confirm { when state.allowed == true -> Accepted else -> reject NoConsent } }
      otherwise reject OutOfOrder }
    contract Yes { in Pending on Desk.Confirm when state.allowed must commit Accepted requests exactly [] }
    example No {
      Desk.Open(allowed = false) -> Pending(allowed = false) emit Audit.Saved(allowed = true)
      Desk.Confirm -> reject NoConsent }"
  let r ← analyze src
  expectField (r.examples == 1 && r.reachability.warnings.isEmpty) "lost Boolean branch"
  let (_,app) ← IO.ofExcept (Application.emit src)
  discard <| IO.ofExcept (Application.extract app (some src))
  let conditional := (src.replace "allowed = ok" "allowed = (if ok then true else false)").replace
    "allowed = not ok" "allowed = (if ok then false else true)"
  for process in [conditional,conditional.replace "source Desk" "type Level = Low | High source Desk"] do
    discard <| analyze (process ++ "
      example Confirmed {
        Desk.Open(allowed = true) -> Pending(allowed = true) emit Audit.Saved(allowed = false)
        Desk.Confirm -> Accepted }")
  problem (Snapshot.compile ⟨conditional.replace "then true else false" "then 1 else false",[]⟩) "conditional"
  problem (Snapshot.compile ⟨src.replace "allowed = ok" "allowed = 2",[]⟩) "conditional"
  problem (Snapshot.compile ⟨src.replace "allowed == true" "allowed + 1 > 0",[]⟩) "type mismatch"
  let cfg : Recorded.Config := ⟨"ordered","exclude",#[⟨"open","Desk.Open","commit"⟩],none⟩
  let e : Recorded.Entry := {atMs := 0, name := "open", fields := Lean.Json.mkObj [("allowed",.bool false)]}
  let audit : Recorded.Request := ⟨"Audit.Saved",Lean.Json.mkObj [("allowed",.bool true)]⟩
  let observed ← IO.ofExcept (Recorded.observe r.program cfg
    ⟨"K",#[{e with requests := some [audit]}],1⟩)
  expectField observed.mismatch.isNone "Boolean request payload"

private def recordedTests : IO Unit := do
  for (name,matchesCount,deviations,groups,retries) in
      [("loans",2932,843,1,0),("invoices",168163,17,2,0),("orders",1,1,1,1)] do
    let path := s!"docs/examples/replay/{name}"
    let m ← IO.ofExcept (Snapshot.compile ⟨← readSource (path ++ ".fox"),[]⟩)
    let cfg ← IO.ofExcept (Lean.Json.parse (← readSource (path ++ ".json")) >>= Lean.fromJson?)
    let r ← Recorded.collect m cfg (path ++ ".jsonl")
    expectField (r.matched == matchesCount && r.deviations == deviations && r.skipped == 0 &&
      r.reasons.length == groups && r.retries == retries) s!"misclassified {name}"
    if name == "orders" then
      let e : Recorded.Entry := {
        atMs := 1, name := "paid", delivery := some "send",
        fields := Lean.Json.mkObj [("order",.str "A")]}
      let trace : Recorded.Trace := ⟨"A",#[e,e],1⟩
      problem (Recorded.observe m {cfg with ties := "exclude"} trace) "tied"
      problem (Recorded.observe m cfg {trace with events := #[{e with name := "unknown"}]}) "unmapped"
      let wrong ← IO.ofExcept (Recorded.observe m cfg {trace with key := "B"})
      expectField (wrong.mismatch.any (·.contains "case key")) "case ownership"
      let conflict ← IO.ofExcept (Recorded.observe m {cfg with caseField := none}
        {trace with events := #[e,{e with fields := Lean.Json.mkObj [("order",.str "B")]}]})
      expectField (conflict.mismatch.any (·.contains "reused")) "delivery content changed"
      let ship := fun key => Recorded.Request.mk "Warehouse.Ship" (Lean.Json.mkObj [("order",.str key)])
      let check := fun work => Recorded.observe m cfg {trace with events := #[{e with requests := some work}]}
      let actual ← IO.ofExcept (check [ship "A"])
      expectField (actual.mismatch.isNone && r.unobserved == 0) "matching shipment"
      for wrong in [[],[ship "B"],[ship "A",ship "A"]] do
        let observation ← IO.ofExcept (check wrong)
        expectField (observation.mismatch.any (·.contains "expected requests")) "request mismatch ignored"
      let duplicate ← IO.ofExcept (Recorded.observe m cfg
        {trace with events := #[e,{e with requests := some [ship "A"]}]})
      expectField (duplicate.mismatch.any (·.contains "duplicate delivery")) "shipment on a retry"
      problem (check [⟨"Warehouse.Unknown",e.fields⟩]) "unknown port"
      problem (check [⟨"Warehouse.Ship",Lean.Json.mkObj []⟩]) "wrong fields"
      let malformed := Lean.Json.mkObj [("atMs",.num 0),("name",.str "paid"),("requests",.null)]
      expectField (Lean.fromJson? (α := Recorded.Entry) malformed).isOk.not "null disabled request checks"
      let malformed := Lean.Json.mkObj [("atMs",.num 0),("name",.str "paid"),("outcome",.null)]
      expectField (Lean.fromJson? (α := Recorded.Entry) malformed).isOk.not "null recorded outcome"
      let recorded := {cfg with events := #[⟨"paid","Store.Paid","recorded"⟩]}
      let compare := fun events => Recorded.observe m recorded {trace with events}
      let first := {e with outcome := some "Requested"}
      let again := {e with outcome := some "reject AlreadyRequested"}
      problem (Recorded.observe m cfg {trace with events := #[first]}) "fixed mapping"
      problem (compare #[e]) "missing outcome"
      for invalid in ["commit","recorded","fresh","idle","reject Unknown","Missing"] do
        problem (compare #[{e with outcome := some invalid}]) "unknown outcome"
      let cases ← IO.ofExcept (compare #[first,first,{again with delivery := some "new"}])
      expectField (cases.mismatch.isNone && cases.retries == 1) "same label, distinct decisions"
      let changed ← IO.ofExcept (compare #[first,again])
      expectField (changed.mismatch.any (·.contains "reused")) "duplicate changed outcome"
      let disagreed ← IO.ofExcept (compare #[again])
      expectField (disagreed.mismatch.any (·.contains "observed Requested")) "ignored recorded outcome"
      problem (compare #[again,e]) "missing outcome"
      IO.FS.withTempDir fun dir => do
        let code ← Recorded.run (path ++ ".fox") (path ++ ".json") (path ++ ".jsonl") (some dir)
        let copy ← analyze (← readSource (dir / "Orders_Shipping.replay.fox"))
        expectField (code == 1 && copy.examples == 1) "replay exported a mismatch or retry"

private def timerTests : IO Unit := do
  let deadline ← analyze (← readSource "docs/examples/deadline.fox")
  expectField (deadline.examples == 1) "retry lost original deadline"
  let config : Recorded.Config := ⟨"ordered","error",#[
    ⟨"open","Desk.Ask","Waiting"⟩,⟨"timeout","wake","Queued"⟩],none⟩
  let cancel : Recorded.Request := ⟨"AI.Cancel", Lean.Json.mkObj [("attempt",.num 1)]⟩
  let assign : Recorded.Request := ⟨"People.Assign",Lean.Json.mkObj []⟩
  let timed := fun work => Recorded.observe deadline.program config ⟨"T",#[
    {atMs := 0, name := "open"},
    {atMs := 300001, name := "timeout", requests := some work}],1⟩
  expectField (← IO.ofExcept (timed [cancel,assign])).mismatch.isNone "timeout requests"
  for wrong in [[assign,cancel],[assign],[cancel,assign,assign]] do
    expectField (← IO.ofExcept (timed wrong)).mismatch.isSome "ordered timeout requests"
  let src ← readSource "docs/examples/support.fox"
  let m ← IO.ofExcept (Snapshot.compile ⟨src,[]⟩)
  let cfg : Recorded.Config := ⟨"ordered","exclude",#[
    ⟨"open","Customer.Ask","commit"⟩,⟨"wait","wake","idle"⟩,
    ⟨"answer","Agent.Confident","reject OutOfOrder"⟩],some "ticket"⟩
  let trace : Recorded.Trace := ⟨"T",#[
    {atMs := 0, name := "open", fields := Lean.Json.mkObj [("ticket",.str "T")]},
    {atMs := 300000, name := "wait", requests := some []},
    {atMs := 300001, name := "answer", fields := Lean.Json.mkObj [("answer",.str "a")],
      requests := some [⟨"ReviewQueue.Assign",Lean.Json.mkObj [("ticket",.str "T")]⟩]}],1⟩
  let r ← IO.ofExcept (Recorded.observe m cfg trace)
  expectField (r.mismatch.isNone && r.steps.length == 3 &&
    r.steps.getLast!.contains "then reject OutOfOrder") "lost expiry or required a key on a wake"
  let wake := {cfg with events := #[⟨"wait","wake","recorded"⟩]}
  let wait := fun value => Recorded.observe m wake
    ⟨"T",#[{atMs := 0, name := "wait", outcome := some value}],1⟩
  expectField (← IO.ofExcept (wait "idle")).mismatch.isNone "idle wake observation"
  problem (wait "reject OutOfOrder") "unknown outcome"
  let (_,app) ← IO.ofExcept (Application.emit src)
  let changed := app.replace "some 300000" "some 300001"
  problem (Application.extract changed (some src)) "timer mismatch"
  IO.FS.withTempDir fun dir => do
    let file := dir / "Timer.lean"
    IO.FS.writeFile file (app ++ "
open App_Support_Triage
example : runTimed (.S_WaitingForAI 1) 300000 none = some [] := by rfl
example : runTimed (.S_WaitingForAI 1) 300000 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_ReplyRequested 1) [.W_Outbox_Reply 1 2]] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_WaitingForHuman 1) [.W_ReviewQueue_Assign 1],.reject \"OutOfOrder\"] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some .E_after) = none := by rfl
")
    kernelCheck file
    let path ← Application.write dir (← readSource "docs/examples/upgrade/before.fox")
    let timer ← readSource (dir / path)
    let changed := timer.replace "some 300000" "some 300001"
    IO.FS.writeFile (dir / path) changed
    let cert := dir / "App_Orders_Pending.proof.lean"
    let text ← readSource cert
    IO.FS.writeFile cert ((text.replace timer changed).replace (reprStr timer) (reprStr changed))
    try kernelCheck cert
    catch err =>
      expectField (err.toString.contains "rfl") s!"wrong timer proof failure {err}"
      return
    throw <| IO.userError "altered timer certified"

private def approvalTests : IO Unit := do
  let src ← readSource "docs/examples/approvals.fox"
  let shared := src.replace "key Proposal\nkey Person\ntype Roster = set[Person,3]"
    "import People.Types { User as Person, Group as Roster } key Proposal"
  discard <| IO.ofExcept (Snapshot.compile ⟨shared,["library People.Types key User type Group = set[User,3]"]⟩)
  let verified ← analyze src
  let m := verified.program
  let vote := fun key => Record.mk "Review.Vote" [("who",.num key)]
  let step := fun s e => IO.ofExcept (decideStep m s e)
  let .commit voting _ ← step ⟨"fresh",[]⟩
      ⟨"Desk.Open",[("first",.num 1),("second",.num 2),("third",.num 3)]⟩
    | throw <| IO.userError "valid roster refused"
  let .commit once [] ← step voting (vote 1) | throw <| IO.userError "first vote"
  expectField ((← step once (vote 1)) == .reject "AlreadyVoted") "counted a duplicate"
  expectField ((← step once (vote 4)) == .reject "Ineligible") "unlisted voter"
  let .commit reset [] ← step once ⟨"Review.Withdraw",[("who",.num 1)]⟩
    | throw <| IO.userError "withdrawal failed"
  let .commit second [] ← step reset (vote 2) | throw <| IO.userError "withdrawal ignored"
  let .commit final [request] ← step second (vote 3) | throw <| IO.userError "two votes"
  expectField (final.tag == "Approved" && request.tag == "Decisions.Approve") "approval"
  problem (Application.normalize (src.replace "Person,3" "Person,0")) "capacity"
  problem (Application.normalize (src.replace "Person,3" "Proposal,3")) "wrong type"
  discard <| IO.ofExcept (Application.emit src)
  let setOps ← analyze "module People.Panel key Meeting key Person type Team = set[Person,3]
    source Desk = Add(who: Person) | Remove(who: Person)
    process Panel by Meeting {
      state Open(team: Team)
      start Desk.Add(who) -> Open(team = members(who))
      in Open {
        on Desk.Add(who) {
          require size(state.team) < 3 or contains(state.team, who) else -> reject Full
          -> Open(team = insert(state.team, who))
        }
        on Desk.Remove(who) -> Open(team = remove(state.team, who))
      }
      otherwise reject Closed
    }
    contract Idempotent {
      in Open on Desk.Add when contains(state.team, event.who)
      must commit Open(team = state.team) requests exactly []
    }
    contract RemoveMember within valid {
      in Open on Desk.Remove
      must commit to Open ensuring not contains(next.team, event.who) requests exactly []
    }"
  expectField (setOps.findings.all Finding.matches) "failed set operations"
  let billing ← readSource "docs/examples/billing.fox"
  let bills ← analyze billing
  expectField (bills.examples == 1) "invoice examples"
  for bad in [billing.replace "members(id)" "members(id,id)",
      billing.replace "when size(state.seen) == 2 -> reject Full" "when size(state.seen) == 0 -> reject Full"] do
    let test ← IO.ofExcept (Snapshot.compile ⟨bad,[]⟩)
    let findings ← solve (obligations test)
    expectField (findings.any (!·.matches)) "unsafe set update passed"

private def migrationTests : IO Unit := do
  let load := fun name => readSource s!"docs/examples/upgrade/{name}.fox"
  let before ← IO.ofExcept (Parser.parse (← load "before"))
  let map ← IO.ofExcept (Parser.parse (← load "map"))
  let src ← load "after"
  let check := fun s => Parser.parse s >>= Migration.check before map
  discard <| IO.ofExcept (check src)
  for change in [src.replace "5min" "6min",src.replace " emit Queue.Send(job)" "",
      src.replace "matching job else -> reject OldAttempt" ""] do
    problem (check change) "beyond a state rename"

private def searchTests : IO Unit := do
  let qs := #[Query.mk "first" .yes true, Query.mk "opposite" .yes false, Query.mk "last" .no false]
  let (unique,slots) := groupQueries qs
  let findings ← solve qs
  expectField (unique.size == 2 && slots == #[0,0,1] && findings.map Finding.query == qs &&
      findings.map Finding.matches == #[true,false,true]) "lost solver obligation"
  expectField (!Graph.check 0 (fun _ => .ok [0]) [0] [[]]) "missing successor"
  let buttons ← analyze "module Review.Path
    key File
    type Count = Int[0..9]
    source Desk = Submit | Next | Alternative | Publish
    process Draft by File {
      state Working(count: Count) | Done
      start Desk.Submit -> Working(count = 0)
      in Working(count) {
        on Desk.Next when count < 9 -> Working(count = count + 1) else -> reject End
        on Desk.Alternative when count < 9 -> Working(count = count + 1) else -> reject End
        on Desk.Publish when count == 9 -> Done else -> reject Early
      }
      otherwise reject Closed
    }
    cover Published { in Working on Desk.Publish yields commit to Done requests exactly [] }"
  expectField (buttons.paths == 11 && buttons.covers.length == 1) "duplicate symbolic paths"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "job.fox") "module Desk.Work key Job source Desk = Finish
      process Work by Job { state Done start Desk.Finish -> Done otherwise reject Closed }"
    discard <| Flow.analyze dir "flow Workers { use Desk.Work as Worker finish Done
      accept Worker.Desk.Finish check 8 cases always(possible(finished)) }"
  let flow := "flow Review {
    use Support.Triage as A finish ReplyRequested
    use Support.Triage as B finish ReplyRequested
    accept A.Customer.Ask
    check possible(A.WaitingForHuman) }"
  discard <| Flow.analyze "docs/examples" flow
  let parallel := flow.replace "check" "accept B.Customer.Ask
    check possible(A.WaitingForHuman and B.WaitingForAI)
    check possible(B.WaitingForHuman and A.WaitingForAI) check"
  discard <| Flow.analyze "docs/examples" parallel
  let three := parallel.replace "accept A.Customer.Ask" "use Support.Triage as C finish ReplyRequested
    accept A.Customer.Ask accept C.Customer.Ask"
  let v ← Flow.analyze "docs/examples" three
  expectField (v.zones.isSome && v.graphs.isEmpty) "expected symbolic clock analysis"
  expectField (v.certificate.contains "Zone.verified") "missing host proof for zones"
  let impossible := three.replace "check possible(A.WaitingForHuman)" "check AF(finished)"
  try discard <| Flow.analyze "docs/examples" impossible
  catch e =>
    expectField (e.toString.contains "failed 1 case assertion") s!"wrong clock failure {e}"
    return
  throw <| IO.userError "accepted an impossible clock claim"

private def scalarTests : IO Unit := do
  let before ← readSource "docs/examples/rates/before.fox"
  let after ← readSource "docs/examples/rates/after.fox"
  let mapping ← readSource "docs/examples/rates/upgrade.fox"
  let parse := fun s => IO.ofExcept (Parser.parse s)
  let a ← parse before
  let b ← parse after
  let map ← parse mapping
  let layout ← IO.ofExcept (Migration.plan a map b)
  let r := Record.mk "Priced" [("lane",.num 1),("price",.num 10000)]
  let s := layout.apply ⟨{state := r},[r],45,[],["sent"]⟩
  let expected := Record.mk "Quoted" [("service",.num 1),("price",.num 10000)]
  expectField (s.book.state == expected && s.undo == [expected] && s.enteredAtMs == 45 &&
    s.deliveries == ["sent"]) "payload transport lost values"
  problem (Migration.plan a (← parse (mapping.replace "service = lane" "service = price")) b) "copy lane"
  problem (Migration.plan a map (← parse (after.replace "100.00" "101.00"))) "beyond a state rename"
  problem (Migration.plan a (← parse (mapping.replace "source Cart" "sink Cart")) b) "unknown Cart"
  let compile := fun src => Snapshot.compile ⟨src,[]⟩
  problem (compile (before.replace "100.00" "100.0")) "type mismatch"
  problem (compile (before.replace "0.01" "0.001")) "inconsistent scale"
  problem (compile (before.replace "else -> Standard" "")) "else result"
  problem (compile (before.replace "else -> Standard" "else -> route(tier, price)")) "unknown route"
  problem (compile (before.replace "price >= 100.00" "tier >= Express")) "ordered comparison"
  problem (compile (before.replace "route(tier, price)" "route(price, tier)")) "expected Tier"
  problem (compile (before.replace "else -> Standard" "else -> Express")) "expected Lane"
  problem (compile (before.replace "tier == Express or price" "state is fresh or price")) "cannot inspect"
  let flags := "module Allow key Person
    source Desk = Open(allowed: Bool)
    policy invert(allowed: Bool) -> Bool { when allowed == true -> false else -> true }
    process Consent by Person { state Saved(allowed: Bool)
      start Desk.Open(allowed) -> Saved(allowed = invert(allowed)) otherwise reject Done }
    example No { Desk.Open(allowed = true) -> Saved(allowed = false) }"
  discard <| analyze flags
  let price ← analyze before
  let cfg : Recorded.Config := ⟨"ordered","error",#[⟨"quote","Cart.Submit","Priced"⟩],none⟩
  let replay := fun text => do
    let fields ← Lean.Json.parse text
    Recorded.observe price.program cfg ⟨"K",#[{atMs := 0, name := "quote", fields}],1⟩ (Scalar.literalTypes a)
  let observed ← IO.ofExcept (replay "{\"price\":100.00,\"tier\":\"Regular\"}")
  expectField (observed.steps.head!.contains "Priced(lane = 1, price = 10000)") "lost decimal threshold"
  problem (replay "{\"price\":100,\"tier\":\"Regular\"}") "wrong decimal scale"
  let (_,app) ← IO.ofExcept (Application.emit before)
  problem (Application.extract app (some (before.replace "Regular" "Saver"))) "differ"
  let tags ← readSource "docs/examples/membership.fox"
  discard <| analyze tags
  problem (compile (tags.replace "Paid -> Plus" "")) "incomplete match"
  problem (compile (tags.replace "Paid -> Plus" "Free -> Plus")) "repeated"
  problem (compile (tags.replace "event is Desk.Leave" "event is Desk.Other")) "unknown Desk.Other"
  let exact := "module Totals key Order
    type USD = decimal[0.00..1.00] type EUR = decimal[0.00..1.00]
    source Desk = Add
    process P by Order { state Closed(total: USD)
      start Desk.Add -> Closed(total = 0.10 + 0.20)
      otherwise reject Finished }
    example Addition { Desk.Add -> Closed(total = 0.30) }"
  discard <| analyze exact
  problem (compile (exact.replace "0.10 + 0.20" "10")) "expected USD"
  problem (compile (exact.replace "Desk = Add" "Desk = Add(x: EUR)"
    |>.replace "0.10 + 0.20" "event.x")) "expected USD"
  IO.FS.withTempDir fun dir => do
    for src in [before,tags,exact] do discard <| Application.write dir src

private def collectionTests : IO Unit := do
  let queue ← readSource "docs/examples/queue.fox"
  let compile := fun src => Snapshot.compile ⟨src,[]⟩
  problem (compile (queue.replace "Score,2" "Score,17")) "capacity"
  problem (compile (queue.replace "atOr(state.queue, 0" "atOr(state.queue, 2")) "index"
  problem (compile (queue.replace "optional[Score]" "optional[Entries]")) "scalar element"
  problem (compile (queue.replace "present(next.selected)" "present(next.queue)")) "expected an optional"
  for bad in [queue.replace "size(state.queue) < 2" "size(state.queue) <= 2",
      queue.replace "size(state.queue) > 0" "size(state.queue) >= 0"] do
    let findings ← solve (obligations (← IO.ofExcept (compile bad)))
    expectField (findings.any fun f => !f.matches && f.query.label.contains "output range")
      "missed collection overflow or underflow"
  let copy := "module Receive key K type Score = Int[0..9]
    type Entries = sequence[Score,3]
    source Desk = Open(queue: Entries)
    process P by K { state Done(queue: Entries)
      start Desk.Open -> Done(queue = event.queue)
      otherwise reject Closed }
    example Copy { Desk.Open(queue = items(7, 7)) -> Done(queue = items(7, 7)) }"
  discard <| analyze copy
  let newer := copy.replace "Done(queue" "Done(pendingList"
  let map ← IO.ofExcept (Parser.parse "migrate Receive process P {
    state Done(queue) -> Done(pendingList = queue) }")
  let layout ← IO.ofExcept (Migration.plan (← IO.ofExcept (Parser.parse copy)) map
    (← IO.ofExcept (Parser.parse newer)))
  let renamed := layout.record ⟨"Done",[("queueCount",.num 0),("queueItem3",.num 7)]⟩
  expectField (renamed.fields == [("pendingListCount",.num 0),("pendingListItem3",.num 7)])
    "migration missed expanded storage"
  IO.FS.withTempDir fun dir => discard <| Application.write dir queue

/-- Z3 gets the three roundings as text, so they are compared with the Lean ones here. -/
private def roundingTests : IO Unit := do
  let numbers := (List.range 61).map fun n => Expr.num (Int.ofNat n - 30)
  let divisors := (List.range 9).map fun n => Expr.num (Int.ofNat n + 1)
  let same := fun mode => numbers.flatMap fun x => divisors.map fun d =>
    Expr.op "==" (.op mode x d) (.num ((Expr.op mode x d).val []))
  let findings ← solve (roundings.toArray.map fun mode => Query.mk mode ((same mode).foldl Expr.conj .yes) true)
  expectField (findings.size == 3 && findings.all Finding.matches) "Z3 and Lean round differently"

def fieldTests : IO Unit := do
  scalarTests
  collectionTests
  booleanTests
  recordedTests
  approvalTests
  migrationTests
  searchTests
  roundingTests
  timerTests
  IO.println "Recorded cases, bounded sets, migrations, solver groups and generated timers OK"

def main : IO Unit := fieldTests
