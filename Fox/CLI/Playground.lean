import Fox.Application
import Fox.CLI.Output

open Fox
open Lean (Json toJson)

/-- Keep the playground on a single source. Only the CLI can read imports or
    invoke Lean to certify generated code. -/
private def checkSource (action file : String) (sink : Diagnostic.Sink) : IO CLI.Result := do
  let source ← readSource file
  Diagnostic.withSource file source (sink := sink) do
    let doc ← IO.ofExcept (Parser.parse source)
    if doc.kind == "flow" then
      let names := (doc.all "participant").map fun n => (n.one "path").text
      throw <| IO.userError s!"flows need the local compiler. Save the flow beside {String.intercalate ", " names.eraseDups} and run ./vowfox check {file}"
    if doc.kind == "library" || !(doc.all "include").isEmpty then
      throw <| IO.userError "imports need local files. Save the library beside the process and run ./vowfox check on the process"
    let r ← analyzeSnapshot ⟨source, []⟩ file (sink := sink)
    let report : CLI.Result := { text := r.result file false false, status := CLI.status r.coverageIssues false }
    if action == "check" then return report
    let (name, code) ← IO.ofExcept (Application.emit source)
    let command := if r.coverageIssues.isEmpty then "./vowfox generate" else "./vowfox generate --allow-partial"
    return { report with
      text := s!"Source recovery passed. Run {command} locally for the Lean proof.\n{report.text}"
      details := Json.mkObj [("files", Json.mkObj [(name ++ ".lean", toJson code)])] }

def main (args : List String) : IO UInt32 := do
  let [action, file] := args | return 2
  unless action == "check" || action == "preview" do return 2
  let result ← CLI.capture file (checkSource action file)
  let response := (result.json file).setObjVal! "output" (toJson (result.text ++ result.stderr))
  IO.println response.compress
  return 0
