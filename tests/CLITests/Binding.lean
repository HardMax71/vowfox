import TestSupport.CLI

open Lean System
namespace CLITests.Binding

private def binary := ".lake/build/bin/vowfox"
private def greeting := "{\"ready\":true,\"sourceCertified\":true}\n"

private def issue (dir : FilePath) (file name : String) : IO (FilePath × FilePath) := do
  let cert := dir / (name ++ ".lean")
  let plan := dir / "worker.turn"
  discard <| vowfox #["prove","--strict","--out",dir.toString,file]
  let text ← IO.FS.readFile cert
  contains text "theorem executableDecisions"
  contains text "theorem executablePolicy"
  let packed ← run {cmd := binary, args := #["pack",file]}
  IO.FS.writeFile plan packed.stdout
  return (cert,plan)

private def worker (cert plan : FilePath) :=
  #["run","--ready","--proof",cert.toString,plan.toString]

-- Even a waiting request must get neither a startup greeting nor a decision.
private def refused (cert plan : FilePath) (input : Json) (message : String) : IO Unit := do
  let out ← run {cmd := binary, args := worker cert plan} 2 (input.compress ++ "\n")
  require out.stdout.isEmpty s!"output before verification: {out.stdout}"
  contains out.stderr message

private def ordinary : IO Unit := IO.FS.withTempDir fun dir => do
  let (cert,plan) ← issue dir "docs/examples/deadline.fox" "Support_Deadline"
  let request := json% {state: "Waiting", fields: {attempt: 1}, ageMs: 300001, event: "Desk.Retry"}
  let bytes ← IO.FS.readFile plan
  let changed ← swap bytes "emit People.Assign" ""
  let desc ← one #["describe","--proof",cert.toString,plan.toString]
  expect desc <| json% {status: "described", protocol: "ordinary", wireFormat: "vowfox.jsonl/1", sourceCertified: true,
    certified: false, states: {Waiting: {firstExpiryMs: 300001}}}

  -- A different Fox package inherited from a parent process must not
  -- supply the semantics, even when a valid checkout appears later.
  let some modules ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "run with lake env"
  IO.FS.createDirAll (dir / "Fox")
  let shadow := System.SearchPath.toString (dir :: System.SearchPath.parse modules)
  for (args,code) in [(worker cert plan, 2), (#["describe","--proof",cert.toString,plan.toString], 3)] do
    let out ← run {cmd := binary, args, env := #[("LEAN_PATH",some shadow)]} code
    require out.stdout.isEmpty "accepted unrelated proof modules"
    contains out.stderr "no matching local proof modules"

  -- After readiness the loaded policy must be independent of both input paths.
  let child ← IO.Process.spawn {cmd := binary, args := worker cert plan, stdin := .piped, stdout := .piped}
  try
    require ((← child.stdout.getLine) == greeting) "verified worker did not acknowledge its proof"
    IO.FS.writeFile plan changed
    child.stdin.putStrLn request.compress
    child.stdin.flush
    let cancel := json% {port: "AI.Cancel", fields: {attempt: 1}}
    let work := json% [$cancel, {port: "People.Assign", fields: {}}]
    same (← parse (← child.stdout.getLine)) <| json% {
      state: "Queued", fields: {}, stack: [], ageMs: 0, wakeInMs: null, decision: "reject",
      reason: "Closed", requests: $work, answers: [
        {decision: "commit", state: "Queued", fields: {}, requests: $work},
        {decision: "reject", reason: "Closed"}]}
  finally
    child.kill
    discard child.wait

  -- A plain load still gives the same refusal and state, but loses the handoff.
  let plain ← run {cmd := binary, args := #["run",plan.toString]} 0 (request.compress ++ "\n")
  expect (← parse plain.stdout) <| json% {decision: "reject", reason: "Closed", state: "Queued",
    requests: [{port: "AI.Cancel", fields: {attempt: 1}}]}
  refused cert plan request "differs from the checked source"
  IO.FS.writeFile plan (" " ++ bytes)
  refused cert plan request "differs from the checked source"

  -- Keep the exact input witness and evidence, but edit the supplied proof.
  IO.FS.writeFile plan bytes
  let marker := dir / "ran"
  IO.FS.writeFile cert ((← IO.FS.readFile cert) ++ s!"\n#eval IO.FS.writeFile \"{marker}\" \"ran\"\n")
  refused cert plan request "stale or changed artifact"
  require (!(← marker.pathExists)) "worker executed supplied proof text"

-- Reuse an opaque checkpoint across calls. A duplicate after a correction
-- must preserve both the current balance and the saved input identities.
private def journal : IO Unit := IO.FS.withTempDir fun dir => do
  let (cert,plan) ← issue dir "docs/examples/printing.fox" "Print_Orders"
  let child ← IO.Process.spawn {cmd := binary, args := worker cert plan, stdin := .piped, stdout := .piped}
  try
    require ((← child.stdout.getLine) == greeting) "missing verified journal greeting"
    let post := fun (prior row : Json) => do
      let input := row.setObjVal! "scope" (json% {caseId: "job-A", edition: "1"})
      let input := if prior == Json.null then input.setObjVal! "history" (.arr #[])
        else input.setObjVal! "checkpoint" prior
      child.stdin.putStrLn input.compress
      child.stdin.flush
      parse (← child.stdout.getLine)
    let opened ← post .null (json% {id: "open", revision: 0,
      event: {port: "Desk.Start", fields: {job: "A", total: 12}}})
    let count := json% {id: "c", revision: 1,
      event: {port: "Press.Count", fields: {job: "A", left: 8}}}
    let counted ← post (← get opened "checkpoint") count
    let corrected ← post (← get counted "checkpoint") (json% {id: "edit", revision: 2,
      event: {port: "correct", fields: {actor: "Press", receipt: "c", amount: 2}}})
    let saved ← get corrected "checkpoint"
    let duplicate ← post saved count
    expect duplicate <| json% {reason: "Duplicate", revision: 3, fields: {left: 10}, requests: []}
    same (← get duplicate "checkpoint") saved
  finally
    child.kill
    discard <| child.wait

private def nested : IO Unit := IO.FS.withTempDir fun dir => do
  let (cert,plan) ← issue dir "docs/examples/review/release.fox" "Release-Flow"
  let request := json% {cases: 1, case: 1, afterMs: 0,
    history: [{case: 1, afterMs: 0, event: {port: "Text.Editorial.Desk.Submit", fields: {document: "d"}}}],
    event: {port: "Text.Editorial.Reviewer.Sign", fields: {document: "d"}}}
  let out ← run {cmd := binary, args := worker cert plan} 0 (request.compress ++ "\n")
  require (out.stdout.startsWith greeting) "missing verified flow greeting"
  let reply ← parse (out.stdout.dropPrefix greeting).toString
  expect reply <| json% {decision: "commit", finished: false, requests: [], pendingWake: null}
  same (← get reply "states") <| json% {"Text.Editorial": "Signed", "Text.Legal": "Pending",
    "Images.Editorial": "fresh", "Images.Legal": "fresh"}

  let bytes ← IO.FS.readFile plan
  IO.FS.writeFile plan (← swap bytes "flow Publication {" "flow Publication  {")
  refused cert plan request "differs from the checked source"
  IO.FS.writeFile plan bytes
  IO.FS.removeFile (dir / "Publishing_Review.lean")
  refused cert plan request "Publishing_Review.lean"

def cases : List Case := [
  ("verified startup and immutable ordinary decisions", ordinary),
  ("verified journal correction and duplicate", journal),
  ("verified nested dependency and participant proofs", nested)]

end CLITests.Binding

def main : IO UInt32 := CLITests.runCases (pure CLITests.Binding.cases)
