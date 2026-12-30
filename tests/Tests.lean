import TestSupport.Discovery
import Fox.Check

open Fox

private def exampleTest (path : System.FilePath) : IO Unit := do
  let src ← IO.FS.readFile path
  let r ← analyzeSnapshot (← loadSnapshot (path.parent.getD ".") src)
  IO.FS.withTempDir fun dir => r.write dir true
  IO.println s!"Lean checked {r.program.name} ({r.findings.size} formulas, {r.examples + r.histories} traces)"

def main (args : List String) : IO Unit := do
  let mut suites ← TestSupport.collect "tests/ProofTests"
  for path in ← System.FilePath.walkDir "docs/examples" do
    if path.extension != some "fox" then continue
    let doc ← IO.ofExcept (Parser.parse (← IO.FS.readFile path))
    if doc.kind == "unit" then
      let name := ((path.withExtension "").toString.drop "docs/examples/".length).toString
      suites := ("example/" ++ name,exampleTest path) :: suites
  TestSupport.run suites args
