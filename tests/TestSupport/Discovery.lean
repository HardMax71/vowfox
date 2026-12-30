import Lean.Data.Json

namespace TestSupport

abbrev Suite := String × IO Unit

-- The files themselves are the entry points. Run each with its own
-- Lean environment so that two suites may both define main.
def collect (dir : System.FilePath) : IO (List Suite) := do
  let mut suites := []
  for path in ← dir.walkDir do
    if path.extension != some "lean" then continue
    let name := ((path.withExtension "").toString.drop (dir.toString.length + 1)).toString.toLower
    if name.startsWith "-" then throw <| IO.userError s!"test name conflicts with options: {path}"
    let test := do
      let code ← (← IO.Process.spawn {cmd := "lean", args := #["--run",path.toString]}).wait
      unless code == 0 do throw <| IO.userError s!"{path} exited with {code}"
    suites := (name,test) :: suites
  if suites.isEmpty then throw <| IO.userError s!"no tests found in {dir}"
  return suites

private def runSuite (suite : Suite) : IO Unit := do
  let (name,test) := suite
  let start ← IO.monoMsNow
  IO.println s!"Running {name}"
  (← IO.getStdout).flush
  try test
  catch err => throw <| IO.userError s!"{name} failed: {err}"
  IO.println s!"{name} passed in {(← IO.monoMsNow) - start}ms"

def run (found : List Suite) (args : List String) : IO Unit := do
  let suites := found.mergeSort fun x y => x.1 ≤ y.1
  let names := suites.map Prod.fst
  unless names.eraseDups.length == names.length do throw <| IO.userError "duplicate test suite name"
  match args with
  | ["--list"] => IO.println (Lean.toJson names).compress
  | [name] =>
    let some test := suites.lookup name | throw <| IO.userError s!"unknown test suite {name}"
    runSuite (name,test)
  | [] =>
    -- Limit concurrent Lean processes even when many examples are added.
    let mut failures := 0
    for i in [:suites.length:4] do
      let group := (suites.drop i).take 4
      let jobs ← group.mapM fun s => IO.asTask (runSuite s)
      for job in jobs do
        if let .error e ← IO.wait job then
          IO.eprintln e
          failures := failures + 1
    if failures > 0 then throw <| IO.userError s!"{failures} test suites failed"
    IO.println s!"{suites.length} suites passed"
  | _ => throw <| IO.userError "expected a suite name or --list"

end TestSupport
