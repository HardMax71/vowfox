import Fox.Application
import Fox.FlowReview
import Fox.Migration
import Fox.Recorded
-- The certificates and generated libraries import these modules directly.
import Fox.ExtensionProof
import Fox.Timed

open Fox

private def version := "Vowfox v0.0.1-alpha"

private def usage := "./vow (parse|check|prove) [--out DIR] FILE.vow ...
./vow migrate BEFORE.vow MAP.vow AFTER.vow
./vow replay [--out DIR] FILE.vow MAP.json LOG.jsonl
./vow generate --out DIR FILE.vow
./vow extract [--against FILE.vow] FILE.lean"

private def quantity (n : Nat) (noun : String) : String :=
  s!"{n} {noun}{if n == 1 then "" else "s"}"

private def runFile (mode file : String) (out : Option System.FilePath) : IO UInt32 := do
  let source ← readSource file
  if mode == "generate" then
    let some dest := out | throw (IO.userError "generate requires --out DIR")
    let name ← Application.write dest source
    IO.println s!"{file}  generated {dest / name}, recovery and Lean decision proof passed"
    return 0
  if mode == "parse" then
    let n ← IO.ofExcept (Parser.parse source)
    IO.println s!"{file}  syntax OK ({n.kind})"
    return 0
  let dir := (System.FilePath.mk file).parent.getD "."
  let prove := mode == "prove"
  let doc ← IO.ofExcept (Parser.parse source)
  if doc.kind == "migration" then throw <| IO.userError "unsupported standalone migration, use ./vow migrate BEFORE.vow MAP.vow AFTER.vow"
  if doc.kind == "library" then throw <| IO.userError "check a process that imports this library"
  if let some dest := out then
    let stem := if doc.kind == "flow" then doc.word 1 ++ "-Flow" else (doc.arg 1).text.replace "." "_"
    let report := dest / (stem ++ ".review.md")
    if ← report.pathExists then IO.FS.removeFile report
  if doc.kind == "flow" then
    let v ← Flow.analyze dir source
    if let some dest := out then v.writeReviewed dest prove
    else if prove then IO.FS.withTempDir (fun dest => v.write dest true)
    IO.println s!"{file}  {quantity v.checks.length "flow assertion"} passed{if prove then ", Lean checked participants, reachable graphs and temporal formulas" else ""}"
    IO.println s!"  {String.intercalate ", " v.inlets}"
    for g in v.graphs do
      IO.println s!"  {quantity g.size "case"}, {quantity g.nodes.size "reachable configuration"}, successful batches only, no fairness"
    return 0
  let r ← analyzeSnapshot (← loadSnapshot dir source)
  if let some dir := out then r.write dir prove
  else if prove then IO.FS.withTempDir (fun dir => r.write dir true)
  let sat := (r.findings.filter (·.sat)).size
  let result := if prove then "Lean checked source decisions, model and formulas" else "Z3 checked local formulas"
  IO.println s!"{file}  {result}"
  IO.println s!"  {quantity r.program.routes.length "route"}, {sat} witnesses, {quantity (r.findings.size - sat) "exclusion"}, {quantity r.examples "example"}, {r.paths} symbolic prefixes"
  for c in r.program.annotations.filter (·.kind == "progress") do
    let assumptions := (c.all "assumption").map Node.text
    let scope := if assumptions.isEmpty then "without assumptions"
                 else "assuming " ++ String.intercalate ", " assumptions
    IO.println s!"  progress {c.word 1} {scope}"
  IO.println s!"  {r.reviewSummary}"
  if !r.duties.isEmpty then
    IO.println s!"  {quantity r.duties.length "commitment"}, journal histories checked {r.histories}"
  return 0

private def failure (file : String) (e : IO.Error) : IO UInt32 := do
  let status := Review.failureStatus e.toString
  let detail := if status == "inconclusive" then (e.toString.dropPrefix "inconclusive: ").toString
                else e.toString
  IO.eprintln s!"{file}  {status}  {detail}"
  return if status == "inconclusive" then 3 else 1

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println version; return 0
  if args == ["--help"] then IO.println usage; return 0
  let mode :: rest := args | IO.eprintln usage; return 2
  if mode == "migrate" then
    let [oldFile,mapFile,newFile] := rest | IO.eprintln usage; return 2
    try
      Migration.run oldFile mapFile newFile
      return 0
    catch e => return ← failure mapFile e
  if mode == "extract" then
    let (against, files) := match rest with
      | ["--against", src, file] => (some src, [file])
      | [file] => (none, [file])
      | _ => (none, [])
    let [file] := files | IO.eprintln usage; return 2
    try
      let src ← against.mapM (fun s => readSource s)
      IO.print (← IO.ofExcept (Application.extract (← readSource file) src))
      return 0
    catch e => return ← failure file e
  let (out, files) := match rest with
    | "--out" :: dir :: files => (some (System.FilePath.mk dir), files)
    | _ => (none, rest)
  if mode == "replay" then
    let [file,config,log] := files | IO.eprintln usage; return 2
    try return ← Recorded.run file config log out
    catch e => return ← failure file e
  if !["parse","check","prove","generate"].contains mode || files.isEmpty ||
      (mode == "parse" && out.isSome) || (mode == "generate" && (out.isNone || files.length != 1)) then
    IO.eprintln usage
    return 2
  let mut exitCode := 0
  for file in files do
    try
      exitCode := max exitCode (← runFile mode file out)
    catch e =>
      exitCode := max exitCode (← failure file e)
  return exitCode
