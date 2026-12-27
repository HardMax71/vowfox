import CLITests.Harness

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

private def withArchive (test : System.FilePath → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let name ← setting "VOWFOX_PACKAGE"
    discard <| run {cmd := "tar", args := #["-xzf", s!"target/{name}.tar.gz", "-C", dir.toString]}
    test ((← IO.FS.realPath dir) / name)

private def layout : IO Unit := withArchive fun archive => do
  let version ← packed archive #["--version"]
  let expected := s!"Vowfox {← setting "VOWFOX_VERSION"}"
  require (version.trimAscii.toString == expected) s!"version is {version}, expected {expected}"
  for path in [".agents/skills/vowfox/SKILL.md", "integrations/vowfox_mcp.py", "lean-toolchain",
      "LICENSE"] do
    require ((← (archive / path).metadata).byteSize > 0) s!"{path} is empty"

private def standardInput : IO Unit := withArchive fun archive => do
  let source ← IO.FS.readFile (archive / bundled)
  let report ← packed archive #["check", "--strict", "--json", "-"] (stdin := source)
  expect (← parse report) <| json% {status: "ok"}

private def replayExample : IO Unit := withArchive fun archive => do
  discard <| packed archive #["replay", "--exact", "examples/dispatch/flow.fox",
    "examples/replay/dispatch.json", "examples/replay/dispatch.jsonl"]

private def proof : IO Unit := withArchive fun archive => IO.FS.withTempDir fun dir => do
  discard <| packed archive #["prove", "--out", dir.toString, bundled]
  discard <| packed archive #["verify", bundled, s!"{dir}/Shop_Limit.lean"]

private def emptyPath : IO Unit := withArchive fun archive => do
  let empty := some "/nonexistent"
  discard <| packed archive (path := empty) #["check", bundled, "examples/handoff.fox",
    "examples/refund.fox", "examples/shared.fox"]
  let toolchain := (← IO.FS.readFile (archive / "lean-toolchain")).trimAscii
  contains (← packed archive #["prove", bundled] 3 (path := empty)) s!"Install {toolchain} with Elan"

def package : IO (List Case) := do
  let cases := [
    ("layout", layout),
    ("standard input", standardInput),
    ("replay", replayExample),
    ("proof", proof)
  ]
  -- Only this archive includes Z3.
  if (← setting "VOWFOX_PACKAGE") == "vowfox-linux-x86_64" then
    return cases ++ [("empty PATH", emptyPath)]
  return cases

end CLITests
