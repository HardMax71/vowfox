import Fox.Application

open Fox

/-- The web service accepts a single source string. It cannot resolve imports from
    the host or invoke Lean on uploaded text. Only the CLI certifies generated code. -/
def main (args : List String) : IO UInt32 := do
  let [action, file] := args | return 2
  unless action == "check" || action == "preview" do return 2
  try
    let source ← readSource file
    let r ← analyze source
    if action == "preview" then
      let (name, code) ← IO.ofExcept (Application.emit source)
      IO.FS.createDirAll "out"
      IO.FS.writeFile ("out/" ++ name ++ ".lean") code
      IO.println "Source recovery passed. Run ./vow generate locally for the Lean proof."
    IO.println s!"Z3 checked {r.findings.size} local formulas."
    IO.println r.reviewSummary
    for c in r.program.annotations.filter (·.kind == "progress") do
      let assumptions := (c.all "assumption").map Node.text
      unless assumptions.isEmpty do
        IO.println s!"Progress {c.word 1} assumes {String.intercalate ", " assumptions}."
    return (0 : UInt32)
  catch e =>
    let status := Review.failureStatus e.toString
    IO.eprintln s!"{status}  {e}"
    return if status == "inconclusive" then (3 : UInt32) else 1
