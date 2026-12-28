import Fox.Application
import Fox.Codegen.Original
import Fox.Check.Artifacts
import Fox.Application.Audit
import Fox.Flow
import Fox.ExtensionProof

open Fox

private def requireTest (b : Bool) (why : String) : IO Unit := do
  unless b do throw <| IO.userError why

private def rejects (msg : String) (x : Check α) : IO Unit := do
  let .error s := x | throw <| IO.userError s!"expected rejection containing {msg}"
  requireTest (s.contains msg) s!"expected {msg}, got {s}"

private def negativeProof (path : System.FilePath) (msg : String) : IO Unit := do
  try kernelCheck path
  catch e =>
    requireTest (e.toString.contains msg) s!"unexpected proof error {e}"
    return
  throw <| IO.userError "invalid proof accepted"

private def tinySource := "module Tiny
key K type Score = Int[0..3]
source Desk = Put(n: Score)
sink Log = Sent(n: Score) | Ack
process P by K {
  state A | B
  start Desk.Put(n as value) {
    when value < 2 -> A emit Log.Sent(n = value) emit Log.Ack emit Log.Ack
    when value >= 2 -> B
  }
  in A | B { on Desk.Put -> reject Already }
  otherwise reject Other
}
example Small { Desk.Put(n = 0) -> A emit Log.Sent(n = 0) emit Log.Ack emit Log.Ack }
"

private def nativeTests : IO Unit := do
  for source in [tinySource, ← readSource "docs/examples/refund.fox", ← readSource "docs/examples/budget.fox",
      ← readSource "docs/examples/replay/fulfillment.fox", ← readSource "docs/examples/membership.fox",
      ← readSource "tests/codegen/names.fox", ← readSource "tests/codegen/collisions.fox",
      ← readSource "tests/codegen/rounding.fox"] do
    let input : Snapshot := ⟨source,[]⟩
    let m ← IO.ofExcept input.compile
    let normalized ← IO.ofExcept (Application.normalize source)
    if m.name == "Project.Allocation" then
      rejects "missing test witness" (Codegen.scenarios m #[])
      let bad := Record.mk "Draft" [("limit",.num 10),("used",.num 11)]
      rejects "violates an invariant" (Codegen.scenario m "invalid draft" bad [(0,.wake)])
    for t in Codegen.targets do
      let files ← IO.ofExcept (Codegen.emit t m normalized)
      let edited := fun (old new : String) => files.map fun (name,text) => (name, text.replace old new)
      requireTest ((← IO.ofExcept (Codegen.extract t files (some input))) == normalized) "native recovery"
      rejects "trailing code" (Codegen.extract t (files.map fun (name,text) => (name, text ++ "extra")))
      rejects "differs" (Codegen.extract t files.dropLast)
      for (name,_) in files.tail do
        let changed := files.map fun (other,text) => (other, if other == name then text ++ "extra" else text)
        rejects s!"generated code in {name} differs" (Codegen.extract t changed)
      if m.name == "Shop.Returns" then
        rejects "differs" (Codegen.extract t (edited "state_amount < " "state_amount <= "))
        rejects "differs" (Codegen.extract t (edited "RefundsPay" "RefundsDuplicate"))
        rejects "supplied Fox source" (Codegen.extract t files (some ⟨source.replace "SaveTerms" "NewName",[]⟩))
      if m.name == "Billing.Rounding" then
        rejects "differs" (Codegen.extract t (edited "d - 1" "d - 2"))
      if m.name == "Tiny" then
        let pair : String := match t.name with
          | "python" => "t.LogAck(), t.LogAck()"
          | "rust" => "Request::LogAck, Request::LogAck"
          | _ => "Request.LogAck, Request.LogAck"
        rejects "differs" (Codegen.extract t (edited pair "LogAck"))
  IO.FS.withTempDir fun dir => do
    let src := dir / "Demo.fox"
    let lib := dir / "App_Demo.lean"
    Artifacts.update dir src true fun tmp => IO.FS.writeFile (tmp / "App_Demo.lean") "first"
    let file := dir / "App_Demo.py"
    IO.FS.writeFile file "frozen"
    let changed ← try
      Codegen.publish dir fun tmp => do
        IO.FS.writeFile (tmp / "App_Demo.py") "new"
        IO.FS.writeFile (tmp / "App_Demo.rs") "partial"
      pure false
    catch e => pure (e.toString.contains "refusing to overwrite")
    requireTest (changed && (← readSource file) == "frozen" &&
      !(← (dir / "App_Demo.rs").pathExists)) "overwrote a frozen core"

    let blocked ← try
      Artifacts.update dir src true fun tmp => IO.FS.writeFile (tmp / "App_Demo.lean") "second"
      pure false
    catch err => pure (err.toString.contains "frozen application")
    requireTest (blocked && (← readSource lib) == "first") "replaced a frozen companion"

private def profileTests : IO Unit := do
  let check := fun s => (Parser.parse s).bind compile
  rejects "built-in" (check (tinySource.replace "key K" "key Bool key K"))
  rejects "unknown Missing" (check (tinySource ++ "cover Lost { in A | Missing on Desk.Put }"))
  rejects "duplicate Reimburse" (check ((← readSource "docs/examples/delivery.fox") ++ " example Reimburse { undo -> reject Bad }"))
  let shared := "module Groups key K type X = Int[0..4] type Y = Int[0..4]
    source Desk = Put(n: X) | Apply
    process P by K {
      state A(n: X) | B(n: Y)
      start Desk.Put(n) -> A(n)
      in A | B { on Desk.Apply { when state.n > 0 -> B(n = 1) else -> reject Zero } }
      otherwise reject Bad }"
  rejects "inconsistent type" (check shared)
  rejects "inconsistent bindings" (check (shared.replace "in A | B" "in A(n) | B(n)" |>.replace "state.n" "n"))
  discard <| IO.ofExcept (check (shared.replace "B(n: Y)" "B(n: X)"))
  for name in ["budget","printing"] do
    discard <| IO.ofExcept (Application.emit (← readSource s!"docs/examples/{name}.fox"))

private def snapshotTests : IO Unit := IO.FS.withTempDir fun dir => do
  let input := ["// Проверка 🦊\r\n\n", "x\r", ""]
  let path := dir / "Lines.lean"
  let test := fun strings =>
    "import Fox.Certificate.Embedding\ndef inputLines : List (List String) := " ++
    reprStr (input.map (·.splitOn "\n")) ++ "\n" ++ Embedding.witness strings
  let original ← IO.ofExcept (Codegen.readOriginal (test input))
  requireTest (original.source :: original.libraries == input) "lost source bytes"
  rejects "invalid byte" (Codegen.readOriginal ("\n" ++ (Embedding.witness ["a"]).replace "[97]" "[256]"))
  IO.FS.writeFile path (test input)
  kernelCheck path
  IO.FS.writeFile path (test (input.map (·.replace "\r" "")))
  negativeProof path "false"
  IO.FS.writeBinFile (dir / "bad.fox") ⟨#[0xFF]⟩
  let bad ← try discard <| readSource (dir / "bad.fox"); pure false
            catch _ => pure true
  requireTest bad "accepted invalid UTF-8"

private def recoverTests : IO Unit := do
  for name in ["credit","delivery","heartbeat","polling","manufacturing","refund","support","retry","intervention","fees"] do
    let s ← readSource s!"docs/examples/{name}.fox"
    let (_,app) ← IO.ofExcept (Application.emit s)
    let recovered ← IO.ofExcept (Extract.recover app)
    let norm ← IO.ofExcept (Application.normalize s)
    requireTest (recovered == norm && (← IO.ofExcept (Application.normalize norm)) == norm) name
  let s ← readSource "docs/examples/refund.fox"
  let (_,app) ← IO.ofExcept (Application.emit s)
  let changed := app.replace "state_amount < state_limit" "state_amount ≤ state_limit"
  let newText ← IO.ofExcept (Application.extract changed)
  requireTest (newText.contains "when (state.amount <= state.limit)") "reader ignored executable changes"
  rejects "differ" (Application.extract changed (some s))
  rejects "differ" (Application.extract (app.replace "SaveTerms" "NewName") (some s))
  let malformed := app.replace "(50000 : Int)" "(50001 : Int)"
  rejects "inconsistent" (Extract.recover malformed)
  rejects "inconsistent" (Application.extract malformed)
  rejects "unexpected code" (Application.extract (app ++ "#eval IO.println 1\n"))
  let (_,tiny) ← IO.ofExcept (Application.emit tinySource)
  let ordered := "(W.W_Log_Sent event_n), (W.W_Log_Ack), (W.W_Log_Ack)"
  let reordered := "(W.W_Log_Ack), (W.W_Log_Sent event_n), (W.W_Log_Ack)"
  for change in [reordered, "(W.W_Log_Sent event_n), (W.W_Log_Ack)"] do
    rejects "differ" (Application.extract (tiny.replace ordered change) (some tinySource))
  let alias := tinySource.replace "value" "alias"
  discard <| IO.ofExcept (Application.extract tiny (some alias))
  requireTest (!tiny.contains "when value" && !tiny.contains "-- fox start") "duplicated executable handlers"
  let s2 := "module Time key K instant At source Desk = Put(t: At)
    process P by K { state A(t: At) start Desk.Put(t) {
      require not (t < 2ms) else -> reject Early
      -> A(t = 20ms) } otherwise reject Bad }"
  discard <| IO.ofExcept (Application.emit s2)

private def executeTests : IO Unit := IO.FS.withTempDir fun dir => do
  let lib ← Application.write dir tinySource
  let file := dir / lib
  let text ← readSource file
  let cert := dir / "App_Tiny.proof.lean"
  let use := dir / "Use.lean"
  IO.FS.writeFile use ((← readSource cert) ++ "
namespace Generated
example {commands last batches}
    (ok : Runtime.replay machine initial commands = .ok (last,batches)) :
    Reachable model last.frame ∧ Valid model last.frame ∧ last.processed.Nodup := by
  obtain ⟨reached,valid,_,ids,unique⟩ := replayVerified ok
  exact ⟨reached,valid,by rw [ids]; exact (List.reverse_perm _).symm.nodup unique⟩
end Generated

open App_Tiny
example : runCase .S_fresh (.E_Desk_Put (-1)) = none := by rfl
example : runCase .S_fresh (.E_Desk_Put 4) = none := by rfl
example : runCase .S_fresh (.E_Desk_Put 1) =
  some (.commit .S_A [.W_Log_Sent 1, .W_Log_Ack, .W_Log_Ack]) := by rfl
example : runCase .S_fresh (.E_Desk_Put 2) = some (.commit .S_B []) := by rfl
example : runCase .S_A (.E_Desk_Put 2) = some (.reject \"Already\") := by rfl
")
  kernelCheck use
  let bad := text.replace "event_n < (2 : Int)" "event_n ≤ (2 : Int)"
  IO.FS.writeFile file bad
  negativeProof cert "application file changed"
  -- Even if somebody changes the embedded application and the companion
  -- together, its decision must still satisfy the independently read source.
  let r ← analyze tinySource
  IO.FS.writeFile cert (Proof.generate r.snapshot r.program r.findings (some ("App_Tiny",bad)))
  negativeProof cert "grind"

private def adapterTests : IO Unit := IO.FS.withTempDir fun dir => do
  let check := fun name (extra : String) => do
    let src ← readSource s!"docs/examples/{name}.fox"
    let (moduleName,app) ← IO.ofExcept (Application.emit src)
    let use := dir / (moduleName ++ ".lean")
    IO.FS.writeFile use (app ++ "\nopen " ++ moduleName ++ "\n" ++ extra)
    kernelCheck use
  check "budget" "
def reserveThenUndo : Except String (Runtime.Store S W) := do
  let (_,a) ← post initial \"open\" 0 0 (.event (.E_Owner_Open 50))
  let (_,b) ← post a \"reserve\" 1 1 (.event (.E_Owner_Reserve 20))
  let (_,c) ← post b \"undo\" 2 2 .undo
  pure c
example : (reserveThenUndo.toOption.map (·.frame.current)) = some (.S_Draft 50 0) := by rfl
"
  check "support" "
def ask : Runtime.Command E := ⟨\"open\",0,42,.event (.E_Customer_Ask 1)⟩
def wake : Runtime.Command E := ⟨\"wake\",1,300043,.wake⟩
example : (Runtime.replay machine initial [ask]).toOption.bind
    (fun p => Runtime.nextWake machine p.1) = some 300043 := by rfl
example : (Runtime.replay machine initial [ask,wake]).toOption.map Prod.snd =
    some [[.W_AI_Draft 1],[.W_ReviewQueue_Assign 1]] := by rfl
example : Runtime.replay machine initial [ask,ask] = .error \"Duplicate\" := by rfl
example : Runtime.replay machine initial [ask,{wake with revision := 0}] =
    .error \"StaleRevision\" := by rfl
def late : Except String (Runtime.Store S W) := do
  let (_,a) ← post initial \"open\" 0 0 (.event (.E_Customer_Ask 1))
  let (_,b) ← post a \"late\" 1 300001 (.event (.E_Agent_Confident 2))
  pure b
example : late.toOption.map (·.outbox) =
    some [.W_AI_Draft 1,.W_ReviewQueue_Assign 1] := by rfl
example : (late.bind fun b => post b \"late\" 2 300002 .wake) =
    .error \"Duplicate\" := by rfl
"
  check "replay/fulfillment" "
def retry : List (Runtime.Command E) := [
  ⟨\"paid\",0,0,.event (.E_Shop_Paid 71 1999)⟩,
  ⟨\"first\",1,1,.event .E_Shop_Cancel⟩,
  ⟨\"declined\",2,2,.event (.E_Depot_Declined 71 1)⟩,
  ⟨\"second\",3,3,.event .E_Shop_Cancel⟩,
  ⟨\"stale\",4,300003,.event (.E_Depot_Stopped 71 1)⟩]
example : (Runtime.replay machine initial retry).toOption.bind
    (fun p => Runtime.nextWake machine p.1) = some 300004 := by rfl
example : (Runtime.replay machine initial (retry ++ [
    ⟨\"stopped\",5,300004,.event (.E_Depot_Stopped 71 2)⟩,
    ⟨\"late\",6,300005,.event (.E_Agent_ConfirmedStop 71 2)⟩,
    ⟨\"bank\",7,300006,.event (.E_Bank_Refunded 71 1999)⟩])).toOption.map
    (fun p => (p.1.frame.current, p.1.outbox)) =
    some (.S_Refunded 71, [.W_Warehouse_Ship 71, .W_Warehouse_Stop 71 1,
      .W_Warehouse_Stop 71 2, .W_Desk_Investigate 71 2, .W_Desk_Close 71 2,
      .W_Payments_Refund 71 1999]) := by rfl
example : runTimed (.S_Review 71 1999 2) 0 (some (.E_Agent_ConfirmedStop 72 2)) =
    some [.reject \"WrongAttempt\"] := by rfl
example : runTimed (.S_Refunding 71 1999) 0 (some (.E_Bank_Refunded 72 1999)) =
    some [.reject \"WrongOrder\"] := by rfl
"
  check "handoff" "
def openTicket : Runtime.Command E := ⟨\"open\",0,10,.event .E_Desk_Ask⟩
def host : Runtime.Adapter Id String S W where
  load := fun _ => initial
  commit := fun key rev next wake =>
    key == \"ticket\" && rev == 0 && next.revision == 1 && wake == some 300011
example : (host.submit machine \"ticket\" openTicket).toOption.isSome = true := by rfl
example : host.submit machine \"conflict\" openTicket = .error \"StaleRevision\" := by rfl
def waiting := (post initial \"open\" 0 10 (.event .E_Desk_Ask)).toOption.map Prod.snd
def lateHost : Runtime.Adapter Id String S W where
  load := fun _ => waiting.getD initial
  commit := fun _ rev next wake =>
    rev == 1 && next.outbox.length == 1 && wake.isNone
example : lateHost.submit machine \"ticket\" ⟨\"late\",1,300011,.event .E_AI_Answer⟩ =
    .ok [.commit .S_Queued [.W_Human_Assign], .reject \"Closed\"] := by rfl
example : lateHost.submit machine \"ticket\" openTicket = .error \"Duplicate\" := by rfl
"
  check "printing" "
example : postJournal {} \"bad\" 0 (.ordinary ⟨\"Desk.Start\",[]⟩) =
    .error \"InvalidInput\" := by rfl
example : (postJournal {} \"open\" 0 (.ordinary ⟨\"Desk.Start\",[(\"job\",.num 7),(\"total\",.num 12)]⟩)).toOption.map
    (fun p => p.2.state.tag) = some \"Printing\" := by rfl
"
  let src ← readSource "docs/examples/dispatch/sale.fox"
  let snap ← loadSnapshot "docs/examples/dispatch" src
  let (_,app) ← IO.ofExcept (Application.emitSnapshot snap)
  let recovered ← IO.ofExcept (Application.extractSnapshot app (some snap))
  requireTest (recovered.contains "key Parcel" && !recovered.contains "import ") "missing imported type"
  rejects "inconsistent" (Application.extract (app.replace "Runtime.post machine" "Runtime.post evil"))

private def replayTests : IO Unit := IO.FS.withTempDir fun dir => do
  let m ← IO.ofExcept (Snapshot.compile ⟨← readSource "docs/examples/printing.fox",[]⟩)
  let some j := (← IO.ofExcept (plan m)).journal | throw <| IO.userError "no journal"
  let entry : String × Nat × Journal.Command :=
    ("open",0,.ordinary ⟨"Desk.Start",[("job",.num 7),("total",.num 12)]⟩)
  let (book,_) ← IO.ofExcept (Audit.replayJournal m j [entry])
  requireTest (book.accepted == [entry] && book.state.tag == "Printing") "journal replay"
  rejects "invalid journal entry" (Audit.replayJournal m j [entry,entry])

  IO.FS.writeFile (dir / "job.fox") "module Test.Flow key Job type Amount = Int[1..316]
    source Desk = Finish(n: Amount)
    process Work by Job { state Done(n: Amount) start Desk.Finish(n) -> Done(n) otherwise reject Closed }"
  let v ← Flow.analyze dir "flow Workers { use Test.Flow as Worker finish Done
    accept Worker.Desk.Finish check always(possible(finished)) }"
  requireTest (v.graphs.head!.nodes.size == 317) "lost payloads in terminal-state reduction"
  let pop := Flow.initial v.model 1
  let input :: _ := Flow.Host.available v.model pop | throw <| IO.userError "no dispatch"
  let some batch ← IO.ofExcept (Flow.Host.dispatch v.model pop input)
    | throw <| IO.userError "dispatch refused"
  let first := ("done",0,input)
  let (last,work) ← IO.ofExcept (Audit.replayFlow v.model pop [first])
  requireTest (last.population == batch.population && work == [batch.work]) "flow replay"
  rejects "repeated ID" (Audit.replayFlow v.model pop [first,("done",1,input)])

private def deliveryTests : IO Unit := do
  let id : Delivery.Id := ⟨"Support","case",1,0⟩
  let apply := fun (n : Nat) => Except.ok (ε := String) (n+1)
  let first ← IO.ofExcept (Delivery.accept ⟨0,fun _ => none⟩ id "draft" apply)
  let other ← IO.ofExcept (Delivery.accept first {id with position := 1} "draft" apply)
  let retry ← IO.ofExcept (Delivery.accept other id "draft" apply)
  requireTest (retry.state == 2) "retry applied twice or identical requests merged"
  rejects "ConflictingDelivery" (Delivery.accept retry id "review" apply)
  let work := Delivery.requests (fun x => x) [["draft","draft"]]
  requireTest (Delivery.requests (fun x => x) [["a"],[],["b","c"]] ==
    [(1,0,"a"),(3,0,"b"),(3,1,"c")]) "lost empty turn or changed request positions"
  let receipts := [(1,1,0,"draft","1"),(2,1,1,"draft","2")]
  let check := Delivery.reconcile toString (fun n _ => apply n) 0 work
  requireTest ((← IO.ofExcept (check 1 receipts)) == 2) "lost acknowledgement"
  rejects "receipt count" (check 0 receipts)
  rejects "receipt mismatch" (check 1 [(1,1,1,"draft","1")])
  rejects "receipt mismatch" (check 1 [(1,1,0,"different","1")])
  rejects "receiver state mismatch" (check 1 [(1,1,0,"draft","0")])
  let recover := Delivery.resume "Support" "case" (fun x => x) toString (fun n _ => apply n)
    0 [["draft","draft"],[],["next"]]
  let restored ← IO.ofExcept (recover 0 3 receipts)
  requireTest (restored.acknowledged == 2 && restored.pending == [(3,0,"next")] &&
    restored.inbox.state == 2) "lost outstanding work after two missing acknowledgements"
  let again ← IO.ofExcept (Delivery.accept restored.inbox id "draft" apply)
  let sent ← IO.ofExcept (Delivery.accept again {id with revision := 3} "next" apply)
  requireTest (again.state == 2 && sent.state == 3) "retry applied twice after restart"
  rejects "ConflictingDelivery" (Delivery.accept restored.inbox id "changed" apply)
  rejects "receipt count" (recover 0 1 receipts)
  rejects "receipt count" (recover 3 3 receipts)
  rejects "receipt count" (recover 0 4 receipts)
  rejects "receipt mismatch" (recover 0 3 receipts.reverse)

def applicationTests : IO Unit := do
  deliveryTests
  replayTests
  profileTests
  snapshotTests
  recoverTests
  nativeTests
  executeTests
  adapterTests
  IO.println "Profile checks, UTF-8 snapshots, independent extraction and certified applications OK"
