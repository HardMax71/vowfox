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
      let doc ← IO.ofExcept (Parser.parse source)
      if doc.kind == "flow" then
        let names := (doc.all "participant").map fun n => (n.one "path").text
        throw <| IO.userError s!"flows need the local compiler. Save the flow beside {String.intercalate ", " names.eraseDups} and run ./vow check {file}"
      if doc.kind == "library" || !(doc.all "include").isEmpty then
        throw <| IO.userError "imports need local files. Save the library beside the process and run ./vow check on the process"
      let r ← analyzeSnapshot ⟨source, []⟩ file
      if action == "preview" then
        let (name, code) ← IO.ofExcept (Application.emit source)
        IO.FS.createDirAll "out"
        IO.FS.writeFile ("out/" ++ name ++ ".lean") code
        let command := if r.coverageIssues.isEmpty then "./vow generate" else "./vow generate --allow-partial"
        IO.println s!"Source recovery passed. Run {command} locally for the Lean proof."
      IO.println (r.result file false false)
      return (0 : UInt32)
  catch e => Diagnostic.failure file e
