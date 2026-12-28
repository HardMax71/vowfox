import CLITests.Agents
import CLITests.Check
import CLITests.MCP
import CLITests.Nested
import CLITests.Package
import CLITests.Replay

open CLITests

private def suites : List (String × IO (List Case)) := [
  ("agents", pure agents),
  ("check", return (← check) ++ nested),
  ("mcp", pure mcp),
  ("package", pure package),
  ("replay", pure replay)
]

private def runCase (name : String) (test : IO Unit) : IO Bool := do
  let start ← IO.monoMsNow
  try
    test
    IO.println s!"{name} passed in {(← IO.monoMsNow) - start}ms"
    return true
  catch err =>
    IO.println s!"{name} FAILED: {err}"
    return false

def main (args : List String) : IO UInt32 := do
  let [suite] := args | throw <| IO.userError "usage: cli-tests SUITE"
  let some cases := suites.lookup suite | throw <| IO.userError s!"unknown test suite {suite}"
  -- Lean runs at most one of these tasks per core.
  let tasks ← (← cases).mapM fun (name, test) => IO.asTask (runCase name test)
  let results ← tasks.mapM fun task => do IO.ofExcept (← IO.wait task)
  let failed := results.count false
  IO.println s!"{results.length - failed} passed, {failed} failed"
  return if failed == 0 then 0 else 1
