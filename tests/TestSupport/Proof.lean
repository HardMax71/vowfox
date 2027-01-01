import Fox.Flow.Review
import Fox.Timed

open Fox

namespace TestSupport

def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

def fails (message : String) (trial : IO Unit) : IO Unit := do
  try trial
  catch err =>
    expect (err.toString.contains message) s!"expected {message}, got {err}"
    return
  throw <| IO.userError s!"missed defect: {message}"

def read (s : String) := IO.FS.readFile ("docs/examples/" ++ s ++ ".fox")

-- Check the composition itself. Use Verification.write for publication
-- tests and for participants that have no independent proof suite.
def checkFlow (dir : System.FilePath) (v : Flow.Verification) : IO Unit := do
  let path := dir / (v.name ++ "-Flow.lean")
  IO.FS.writeFile path v.certificate
  kernelCheck path

def mutate (src old newPart message : String) : IO Unit := do
  let head :: tail := src.splitOn old | throw <| IO.userError "empty input"
  expect (!tail.isEmpty) s!"stale test for {old}"
  let changed := head ++ newPart ++ String.intercalate old tail
  fails message (discard <| analyze changed)

end TestSupport
