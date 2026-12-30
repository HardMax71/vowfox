import TestSupport.CLI

namespace CLITests

/-- The archive keeps the examples at its top level. -/
private def bundled := "examples/limit.fox"

private def setting (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| IO.userError s!"{name} is not set"
  return value

/-- Run the packed binary inside its own folder. -/
private def packed (archive : System.FilePath) (args : Array String) (code : UInt32 := 0)
    (stdin : String := "") (path : Option String := none) : IO String := do
  let process : IO.Process.SpawnArgs :=
    {cmd := (archive / "vowfox").toString, args, cwd := archive}
  let process := match path with
    | some path => {process with env := #[("PATH", some path)], inheritEnv := false}
    | none => process
  let out ← run process code stdin
  return out.stdout ++ out.stderr

private def withArchive (suffix : String) (test : System.FilePath → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let name := (← setting "VOWFOX_PACKAGE") ++ suffix
    discard <| run {cmd := "tar", args := #["-xzf", s!"target/{name}.tar.gz", "-C", dir.toString]}
    test ((← IO.FS.realPath dir) / name)

/-- Without PATH, the archive can only use the Z3 it carries. -/
private def empty := some "/nonexistent"

private def layout (archive : System.FilePath) : IO Unit := do
  let version ← packed archive #["--version"]
  let expected := s!"Vowfox {← setting "VOWFOX_VERSION"}"
  require (version.trimAscii.toString == expected) s!"version is {version}, expected {expected}"
  for path in [".agents/skills/vowfox/SKILL.md", "integrations/vowfox_mcp.py", "LICENSE",
      "licenses/LICENSE", "licenses/Z3", "vowfox.h",
      "clients/client.py", "clients/client.rs", "clients/Client.scala",
      "licenses/vowfox/COPYRIGHT-library.html"] do
    require ((← (archive / path).metadata).byteSize > 0) s!"{path} is empty"

private def portable (archive : System.FilePath) : IO Unit := do
  let plan ← packed archive #["pack", "examples/deadline.fox"] (path := empty)
  IO.FS.writeFile (archive / "policy.turn") plan
  contains plan "vowfox.turn/3"
  let ext := if System.Platform.isOSX then "dylib" else "so"
  require ((← (archive / s!"libvowfox.{ext}").metadata).byteSize > 0) "missing Vowfox library"
  let request := json% {state: "Waiting", fields: {attempt: 1}, ageMs: 300001, event: "Desk.Retry"}
  let result ← packed archive #["run","policy.turn"] 0 (request.compress ++ "\n") empty
  expect (← parse result) <| json% {
    decision: "reject", state: "Queued", reason: "Closed", wakeInMs: null,
    answers: [{decision: "commit"}, {decision: "reject"}],
    requests: [{port: "AI.Cancel"}, {port: "People.Assign"}]}

private def checks (archive : System.FilePath) : IO Unit := do
  discard <| packed archive (path := empty) #["check", bundled, "examples/handoff.fox",
    "examples/refund.fox", "examples/shared.fox"]
  let refund ← IO.FS.readFile (archive / bundled)
  let split := refund.replace "when amount < 5000" "when amount < 4999 or amount == 4999"
  let arithmetic ← packed archive #["diff","--exact","--json",bundled,"-"] 0 split empty
  let comparison ← parse arithmetic
  expect comparison <| json% {status: "equivalent", method: "symbolic guards"}
  let printRun := "examples/printing.fox"
  let original ← IO.FS.readFile (archive / printRun)
  let rewrite := (original.replace "Produce" "Fulfil").replace
    "left = event.left)" "left = event.left + 0)"
  let agreement ← packed archive #["diff","--exact","--json",printRun,"-"] 0 rewrite empty
  let journal ← parse agreement
  expect journal <| json% {status: "equivalent", method: "journal decision agreement"}
  same (← get journal "checks.0.outputCells") (Lean.toJson 1)
  same (← get comparison "checks.0.cells") (Lean.toJson 3)
  same (← get comparison "checks.0.booleanCells") (Lean.toJson 8)
  let d := "examples/entitlements/"
  let review := fun name code => do
    let report ← packed archive #["migrate", "--json", "--review", d ++ "holders.json",
      "--entitlements", d ++ "promise.fox", d ++ "before.fox", d ++ name] code (path := empty)
    parse report
  expect (← review "approved.fox" 0) <| json% {status: "eligible", installed: false}
  expect (← review "loss.fox" 1) <| json% {status: "retained", rootCaseId: "member-3"}
  let running ← packed archive #["migrate", "--json", "--review", d ++ "holders.json",
    "--entitlements", d ++ "running.fox", d ++ "before.fox", d ++ "rebalanced.fox"] 1 (path := empty)
  expect (← parse running) <| json% {status: "retained", installed: false}
  let p := "examples/permits/"
  let split ← packed archive #["migrate", "--json", "--review", p ++ "roster.json",
    "--map", p ++ "split.fox", p ++ "before.fox", p ++ "after.fox"] 0 (path := empty)
  let migrated ← parse split
  same (← get migrated "replacement.rows.1.saved.state") "Appeal"
  same (← get migrated "replacement.rows.1.saved.ageMs") (Lean.toJson 300001)
  discard <| packed archive #["check","--strict","examples/allocation/after.fox"] (path := empty)
  let src := "examples/cold-chain/"
  let flow ← IO.FS.readFile (archive / src / "flow.fox")
  let original ← IO.FS.readFile (archive / src / "inspection.fox")
  IO.FS.createDirAll (archive / "rewrite")
  IO.FS.writeFile (archive / "rewrite/flow.fox") flow
  IO.FS.writeFile (archive / "rewrite/inspection.fox")
    (original.replace "when celsius < 8" "when not (celsius >= 8)")
  let check ← packed archive #["diff", "--exact", "--json", src ++ "flow.fox", "rewrite/flow.fox"]
    (path := empty)
  expect (← parse check) <| json% {status: "equivalent", method: "linked decision agreement"}
  for folder in ["one","two"] do
    IO.FS.createDirAll (archive / folder)
    for file in ["flow.fox","types.fox","sale.fox","pack.fox"] do
      let edited := file == "flow.fox" || (file == "pack.fox" && folder == "two")
      let dir := if edited then "substitution" else "dispatch"
      IO.FS.writeFile (archive / folder / file) (← IO.FS.readFile (archive / "examples" / dir / file))
  let dispatch ← packed archive #["diff", "--exact", "--json", "one/flow.fox", "two/flow.fox"]
    (path := empty)
  expect (← parse dispatch) <| json% {status: "equivalent", method: "child substitution"}
  let paired := "examples/substitution/paired/"
  for file in ["sale.fox","relay.fox","flow.fox","via-relay.fox"] do
    IO.FS.writeFile (archive / "two" / file) (← IO.FS.readFile (archive / paired / file))
  for (entry,method) in [("flow.fox","child substitution"),("via-relay.fox","case closure")] do
    let raw ← packed archive #["diff","--exact","--json",paired ++ entry,"two/" ++ entry]
      (path := empty)
    expect (← parse raw) <| json% {status: "equivalent", method: $(Lean.toJson method)}

private def standardInput (archive : System.FilePath) : IO Unit := do
  let source ← IO.FS.readFile (archive / bundled)
  let report ← packed archive #["check", "--strict", "--json", "-"] (stdin := source)
  expect (← parse report) <| json% {status: "ok"}

private def replayExample (archive : System.FilePath) : IO Unit := do
  discard <| packed archive #["replay", "--exact", "examples/dispatch/flow.fox",
    "examples/replay/dispatch.json", "examples/replay/dispatch.jsonl"]

/-- Lean is on PATH here, so only the missing modules can stop a proof. -/
private def noProof (archive : System.FilePath) : IO Unit := do
  contains (← packed archive #["prove", bundled] 3) "Get the archive with \"-proofs\" in its name"

private def proof (archive : System.FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  discard <| packed archive #["prove", "--out", dir.toString, bundled]
  let certificate := s!"{dir}/Shop_Limit.lean"
  discard <| packed archive #["verify", bundled, certificate]
  let plan := dir / "shop.turn"
  IO.FS.writeFile plan (← packed archive #["pack", bundled])
  let request := json% {state: "fresh", event: {port: "Desk.Request", fields: {amount: 5000}}}
  let args := #["run", "--ready", "--proof", certificate, plan.toString]
  let result ← packed archive args 0 (request.compress ++ "\n")
  let greeting :: reply :: _ := result.splitOn "\n" | throw <| IO.userError result
  expect (← parse greeting) <| json% {ready: true, sourceCertified: true}
  expect (← parse reply) <| json% {decision: "commit", state: "Review"}

private def noLean (archive : System.FilePath) : IO Unit := do
  let toolchain := (← IO.FS.readFile (archive / "lean-toolchain")).trimAscii
  contains (← packed archive #["prove", bundled] 3 (path := empty)) s!"Install {toolchain} with Elan"

def package : List Case := [
  ("layout", withArchive "" layout),
  ("runner", withArchive "" portable),
  ("proofs: runner", withArchive "-proofs" portable),
  ("checks with an empty PATH", withArchive "" checks),
  ("standard input", withArchive "" standardInput),
  ("replay", withArchive "" replayExample),
  ("no proof without the modules", withArchive "" noProof),
  ("proofs: layout", withArchive "-proofs" layout),
  ("proofs: checks with an empty PATH", withArchive "-proofs" checks),
  ("proofs: prove and verify", withArchive "-proofs" proof),
  ("proofs: no Lean", withArchive "-proofs" noLean)
]

end CLITests

def main : IO UInt32 := CLITests.runCases (pure CLITests.package)
