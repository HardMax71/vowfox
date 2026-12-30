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

private def versionCheck (archive : System.FilePath) : IO Unit := do
  let version ← packed archive #["--version"]
  let expected := s!"Vowfox {← setting "VOWFOX_VERSION"}"
  require (version.trimAscii.toString == expected) s!"version is {version}, expected {expected}"

private def layout (archive : System.FilePath) : IO Unit := do
  versionCheck archive
  for path in [".agents/skills/vowfox/SKILL.md", "integrations/vowfox_mcp.py", "LICENSE",
      "licenses/LICENSE", "licenses/Z3", "protocol/README.md"] do
    require ((← (archive / path).metadata).byteSize > 0) s!"{path} is empty"
  for path in ["clients", "vowfox.h", "libvowfox.so", "libvowfox.dylib"] do
    require (!(← (archive / path).pathExists)) s!"unexpected host binding {path}"

/-- The service receives only a worker and a plan. The full archive supplies
    the offline packer, example sources and reference conversations. -/
private def portable (archive host : System.FilePath) : IO Unit := do
  let root := archive / "protocol"
  let mut sessions := 0
  for path in ← root.walkDir do
    if path.extension != some "jsonl" then continue
    let name := path.withExtension ""
    let base := name.withExtension ""
    if name.extension == some "replies" then
      require (← (base.toString ++ ".requests.jsonl" : System.FilePath).pathExists)
        s!"orphaned replies {path}"
      continue
    require (name.extension == some "requests") s!"unrecognised transcript {path}"
    let rel := (base.toString.drop (root.toString.length + 1)).toString
    let plan ← packed archive #["pack", s!"examples/{rel}.fox"] (path := empty)
    contains plan "vowfox.turn/3"
    IO.FS.writeFile (host / "policy.turn") plan
    let info ← packed host #["describe","policy.turn"] (path := empty)
    expect (← parse info) <| json% {wireFormat: "vowfox.jsonl/1", sourceCertified: false}
    let input ← IO.FS.readFile path
    let replies ← IO.FS.readFile (base.toString ++ ".replies.jsonl")
    require (!input.isEmpty && input.endsWith "\n" && replies.endsWith "\n" &&
      (input.splitOn "\n").length == (replies.splitOn "\n").length) s!"unpaired lines in {rel}"
    let result ← packed host #["run","--ready","policy.turn"] 0 input empty
    require (result == "{\"ready\":true}\n" ++ replies) s!"unexpected greeting or replies in {rel}"
    sessions := sessions + 1
  require (sessions > 0) "missing protocol transcripts"

private def worker : IO Unit := withArchive "-worker" fun host => do
  versionCheck host
  for entry in ← host.readDir do
    require (["vowfox", "LICENSE", "licenses"].contains entry.fileName)
      s!"unexpected worker payload {entry.fileName}"
  for path in ["LICENSE", "licenses/LICENSE", "licenses/LICENSES"] do
    require ((← (host / path).metadata).byteSize > 0) s!"{path} is empty"
  withArchive "" fun archive => do
    require ((← IO.FS.readBinFile (archive / "vowfox")) == (← IO.FS.readBinFile (host / "vowfox")))
      "worker and packer executables differ"
    portable archive host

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
  -- A valid plan and certificate still require the proof distribution.
  -- No greeting or decision may precede the failure.
  withArchive "-worker" fun host => do
    let out ← run {cmd := (host / "vowfox").toString, args, cwd := host} 2 (request.compress ++ "\n")
    require out.stdout.isEmpty s!"worker silently accepted proof mode: {out.stdout}"
    contains out.stderr "Get the archive with \"-proofs\" in its name"

private def noLean (archive : System.FilePath) : IO Unit := do
  let toolchain := (← IO.FS.readFile (archive / "lean-toolchain")).trimAscii
  contains (← packed archive #["prove", bundled] 3 (path := empty)) s!"Install {toolchain} with Elan"

def package : List Case := [
  ("layout", withArchive "" layout),
  ("standalone worker", worker),
  ("runner", withArchive "" fun dir => portable dir dir),
  ("proofs: runner", withArchive "-proofs" fun dir => portable dir dir),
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
