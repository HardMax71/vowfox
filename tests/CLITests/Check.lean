import TestSupport.CLI
import Fox.Syntax.Parser

namespace CLITests

-- This deliberately incomplete process has its own negative assertions.
private def partialSource := "docs/examples/credit.fox"

private def partialExample : IO Unit := IO.FS.withTempDir fun dir => do
  let source := partialSource
  contains (← vowfox #["check", source]) "partial  "
  contains (← vowfox #["check", "--strict", source] 1) "error[coverage]"
  contains (← vowfox #["prove", "--out", dir.toString, source] 1) "error[coverage]"
  require (!(← (dir / "Billing_Credits.lean").pathExists)) "a refused proof was written"

private def flowAssertions : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "retry.fox") (← IO.FS.readFile "docs/examples/retry.fox")
  let source := s!"{dir}/shared.fox"
  let body ← before (← IO.FS.readFile "docs/examples/shared.fox") "  check "
  IO.FS.writeFile source (body ++ "}\n")
  contains (← vowfox #["prove", source] 1) "no flow assertions"
  IO.FS.writeFile source (body ++ "  check 2 cases always(not deadlock)\n}\n")
  contains (← vowfox #["check", source] 1) "+300001 ms"

/-- Write the limit example without its contracts. -/
private def partialLimit (dir : System.FilePath) : IO String := do
  let source := s!"{dir}/limit.fox"
  IO.FS.writeFile source (← before (← IO.FS.readFile limit) "contracts complete")
  return source

private def copyDispatch (dir : System.FilePath) : IO System.FilePath := do
  let flow := dir / "dispatch"
  discard <| run {cmd := "cp", args := #["-R", "docs/examples/dispatch", flow.toString]}
  return flow

private def append (file : System.FilePath) (text : String) : IO Unit :=
  IO.FS.withFile file .append (·.putStr text)

private def partialGeneration : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← partialLimit dir
  contains (← vowfox #["generate", "--out", dir.toString, source] 1) "error[coverage]"
  require (!(← (dir / "App_Shop_Limit.lean").pathExists)) "a refused application was written"

private def partialParticipant (action : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let flow ← copyDispatch dir
  let sale := flow / "sale.fox"
  IO.FS.writeFile sale (← before (← IO.FS.readFile sale) "contracts complete")
  contains (← vowfox #[action, "--out", dir.toString, s!"{flow}/flow.fox"] 1)
    "Shipping.Sale: incomplete step contracts"

/-- Verification must use saved evidence, so the `z3` it finds here records any call. -/
private def withoutSolver (dir : System.FilePath)
    (test : Array (String × Option String) → IO Unit) : IO Unit := do
  let trap := dir / "z3"
  IO.FS.writeFile trap "#!/bin/sh\ntouch \"$(dirname \"$0\")/called\"\nexit 1\n"
  IO.setAccessRights trap {user := {read := true, write := true, execution := true}}
  test #[("PATH", some s!"{dir}:{(← IO.getEnv "PATH").getD ""}")]
  require (!(← (dir / "called").pathExists)) "verification called the solver"
  require (!(← (dir / "ran").pathExists)) "verification ran the supplied Lean code"

private def certificateTracksImports : IO Unit := IO.FS.withTempDir fun dir => do
  let flow ← copyDispatch dir
  let source := s!"{flow}/flow.fox"
  let proof := s!"{dir}/Dispatch-Flow.lean"
  discard <| vowfox #["prove", "--out", dir.toString, source]
  discard <| vowfox #["generate", "--strict", "--out", dir.toString, source]
  withoutSolver dir fun env => do
    discard <| vowfox #["verify", source, proof] (env := env)
    discard <| vowfox #["verify", "--strict", source, s!"{dir}/App_Dispatch_Flow.proof.lean"]
      (env := env)
    append (flow / "types.fox") "// changed library\n"
    contains (← vowfox #["verify", source, proof] 1 env) "stale or changed artifact"

private def suppliedLean (action file artifact : String) (strict : Array String)
    (issued verified : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← partialLimit dir
  let proof := s!"{dir}/{file}"
  contains (← vowfox #[action, "--allow-partial", "--out", dir.toString, source]) issued
  contains (← vowfox (#["verify"] ++ strict ++ #[source, proof]) 1) "error[coverage]"
  withoutSolver dir fun env => do
    contains (← vowfox #["verify", "--allow-partial", source, proof] (env := env)) verified
    append (dir / artifact) s!"\n#eval IO.FS.writeFile \"{dir}/ran\" \"unexpected\"\n"
    contains (← vowfox #["verify", "--allow-partial", source, proof] 1 env) "stale or changed artifact"

private def invalidWitness : IO Unit := IO.FS.withTempDir fun dir => do
  let source ← partialLimit dir
  let proof := dir / "Shop_Limit.lean"
  discard <| vowfox #["prove", "--allow-partial", "--out", dir.toString, source]
  withoutSolver dir fun env => do
    let evidence :: body := (← IO.FS.readFile proof).splitOn "\n"
      | throw <| IO.userError "the proof is empty"
    let opening :: rest := evidence.splitOn "[[]"
      | throw <| IO.userError "the proof has no evidence line"
    require (!rest.isEmpty) s!"no empty witness to replace in {evidence}"
    let invalid := opening ++ "[[123]" ++ "[[]".intercalate rest
    IO.FS.writeFile proof ("\n".intercalate (invalid :: body))
    let args := #["verify", "--allow-partial", source, proof.toString]
    contains (← vowfox args 1 env) "invalid witness"
    IO.FS.writeFile proof ("\n".intercalate ("-- vowfox evidence []" :: body))
    contains (← vowfox args 1 env) "incomplete evidence"

private def handoffRoundTrip : IO Unit := IO.FS.withTempDir fun dir => do
  let source := "docs/examples/handoff.fox"
  discard <| vowfox #["generate", "--out", dir.toString, source]
  let recovered := s!"{dir}/recovered.fox"
  IO.FS.writeFile recovered
    (← vowfox #["extract", "--against", source, s!"{dir}/App_Help_Handoff.lean"])
  discard <| vowfox #["check", "--strict", recovered]
  discard <| run {cmd := "lean", args := #["-o", "App_Help_Handoff.olean", "App_Help_Handoff.lean"],
                  cwd := dir}
  let some modules ← IO.getEnv "LEAN_PATH"
    | throw <| IO.userError "LEAN_PATH is not set, run this suite through lake env"
  discard <| run {cmd := "lean", args := #["--run", "docs/examples/HandoffHost.lean"],
                  env := #[("LEAN_PATH", some s!"{dir}:{modules}")]}

def check : IO (List Case) := do
  let files := (← System.FilePath.walkDir "docs/examples").map (·.toString)
  let sources := files.filter fun file => file.endsWith ".fox" && file != partialSource
  let examples := sources.toList.mergeSort.map fun source => (source, do
    let doc ← IO.ofExcept (Fox.Parser.parse (← IO.FS.readFile source))
    let args := #["check","--strict",source]
    match doc.kind with
    | "migration" => contains (← vowfox args 3) "unsupported standalone migration"
    | "library" => contains (← vowfox args 1) "imports this library"
    | _ => discard <| vowfox args)
  return examples ++ [
    ("partial example", partialExample),
    ("flow assertions and timeouts", flowAssertions),
    ("partial generation", partialGeneration),
    ("partial participant in prove", partialParticipant "prove"),
    ("partial participant in generate", partialParticipant "generate"),
    ("certificate tracks imports", certificateTracksImports),
    ("supplied Lean in a proof",
      suppliedLean "prove" "Shop_Limit.lean" "Shop_Limit.lean" #[] "partial proof  " "0/3 routes"),
    ("supplied Lean in an application",
      suppliedLean "generate" "App_Shop_Limit.proof.lean" "App_Shop_Limit.lean" #["--strict"]
        "0/3 routes" "partial proof"),
    ("invalid or missing witness", invalidWitness),
    ("handoff round trip", handoffRoundTrip)
  ]

end CLITests

def main : IO UInt32 := CLITests.runCases CLITests.check
