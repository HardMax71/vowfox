import Fox.Application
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

private def profileTests : IO Unit := do
  let check := fun s => (Parser.parse s).bind compile
  rejects "built-in" (check (tinySource.replace "key K" "key Bool key K"))
  rejects "unknown Missing" (check (tinySource ++ "cover Lost { in A | Missing on Desk.Put }"))
  rejects "duplicate Reimburse" (check ((← readSource "examples/delivery.vow") ++ " example Reimburse { undo -> reject Bad }"))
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
    rejects "unsupported application" (Application.emit (← readSource s!"examples/{name}.vow"))

private def snapshotTests : IO Unit := IO.FS.withTempDir fun dir => do
  let input := ["// Проверка 🦊\r\n\n", "x\r", ""]
  let path := dir / "Lines.lean"
  let test := fun strings =>
    "import Fox.Certificate.Embedding\ndef inputLines : List (List String) := " ++
    reprStr (input.map (·.splitOn "\n")) ++ "\n" ++ Embedding.witness strings
  IO.FS.writeFile path (test input)
  kernelCheck path
  IO.FS.writeFile path (test (input.map (·.replace "\r" "")))
  negativeProof path "false"
  IO.FS.writeBinFile (dir / "bad.vow") ⟨#[0xFF]⟩
  let bad ← try discard <| readSource (dir / "bad.vow"); pure false
            catch _ => pure true
  requireTest bad "accepted invalid UTF-8"

private def recoverTests : IO Unit := do
  for name in ["credit","delivery","heartbeat","polling","manufacturing","refund","support","retry","intervention"] do
    let s ← readSource s!"examples/{name}.vow"
    let (_,app) ← IO.ofExcept (Application.emit s)
    let recovered ← IO.ofExcept (Extract.recover app)
    let norm ← IO.ofExcept (Application.normalize s)
    requireTest (recovered == norm && (← IO.ofExcept (Application.normalize norm)) == norm) name
  let s ← readSource "examples/refund.vow"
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
  let use := dir / "Use.lean"
  IO.FS.writeFile use (text ++ "
open App_Tiny
example : runCase .S_fresh (.E_Desk_Put (-1)) = none := by rfl
example : runCase .S_fresh (.E_Desk_Put 4) = none := by rfl
example : runCase .S_fresh (.E_Desk_Put 1) =
  some (.commit .S_A [.W_Log_Sent 1, .W_Log_Ack, .W_Log_Ack]) := by rfl
example : runCase .S_fresh (.E_Desk_Put 2) = some (.commit .S_B []) := by rfl
example : runCase .S_A (.E_Desk_Put 2) = some (.reject \"Already\") := by rfl
")
  kernelCheck use
  let cert := dir / "App_Tiny.proof.lean"
  let bad := text.replace "event_n < (2 : Int)" "event_n ≤ (2 : Int)"
  IO.FS.writeFile file bad
  negativeProof cert "application file changed"
  -- Even if somebody changes the embedded application and the companion
  -- together, its decision must still satisfy the independently read source.
  let r ← analyze tinySource
  IO.FS.writeFile cert (Proof.generate r.snapshot r.program r.findings (some ("App_Tiny",bad)))
  negativeProof cert "omega"

def applicationTests : IO Unit := do
  profileTests
  snapshotTests
  recoverTests
  executeTests
  IO.println "Profile checks, UTF-8 snapshots, independent extraction and certified applications OK"
