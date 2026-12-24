import Fox.Application

open Fox

/-- The web service accepts a single source string. It cannot resolve imports from
    the host or invoke Lean on uploaded text. Only the CLI certifies generated code. -/
def main (args : List String) : IO UInt32 := do
  let [action, file] := args | return 2
  unless action == "check" || action == "preview" do return 2
  try
    let source ← readSource file
    Diagnostic.withSource file source do
      let r ← analyzeSnapshot ⟨source, []⟩ file
      if action == "preview" then
        let (name, code) ← IO.ofExcept (Application.emit source)
        IO.FS.createDirAll "out"
        IO.FS.writeFile ("out/" ++ name ++ ".lean") code
        IO.println "Source recovery passed. Run ./vow generate locally for the Lean proof."
      IO.println (r.result file false false)
      return (0 : UInt32)
  catch e => Diagnostic.failure file e
