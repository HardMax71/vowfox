import Fox.Application
import Fox.Flow.Review
import Fox.Migration
import Fox.Recorded
-- The certificates and generated libraries import these modules directly.
import Fox.ExtensionProof
import Fox.Timed

open Fox

private def version := "Vowfox v0.0.1-alpha"

private def usage := "./vow parse FILE.vow ...
./vow (check|prove) [--verbose] [--out DIR] FILE.vow ...
./vow migrate BEFORE.vow MAP.vow AFTER.vow
./vow replay [--out DIR] FILE.vow MAP.json LOG.jsonl
./vow generate --out DIR FILE.vow
./vow extract [--against FILE.vow] FILE.lean"

private def runFile (mode file source : String) (out : Option System.FilePath)
    (verbose : Bool) : IO UInt32 := do
  if mode == "generate" then
    let some dest := out | throw (IO.userError "generate requires --out DIR")
    let name ← Application.write dest source file
    IO.println s!"ok  {file}  (generated {dest / name}, verified recovery and decision proof)"
    return 0
  if mode == "parse" then
    let n ← IO.ofExcept (Parser.parse source)
    IO.println s!"ok  {file}  ({n.kind} syntax)"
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
    let v ← Flow.analyzeFile dir source file
    if let some dest := out then v.writeReviewed dest prove
    else if prove then IO.FS.withTempDir (fun dest => v.write dest true)
    let status := if prove then "proved" else "ok"
    let counts := v.graphs.map fun g =>
      let n := v.checks.countP (·.1 == g.size)
      s!"{Diagnostic.quantity n "assertion"} for {Diagnostic.quantity g.size "case"}"
    IO.println s!"{status}  {file}  ({String.intercalate ", " counts})"
    if v.checks.isEmpty then IO.println "warning: no flow assertions were written"
    IO.println "  Only successful batches count. No fairness assumed."
    if verbose then
      IO.println s!"  {String.intercalate ", " v.inlets}"
      for g in v.graphs do
        IO.println s!"  {Diagnostic.quantity g.size "case"}, {Diagnostic.quantity g.nodes.size "reachable configuration"}"
    return 0
  let r ← analyzeSnapshot (← loadSnapshot dir source) file
  if let some dir := out then r.write dir prove
  else if prove then IO.FS.withTempDir (fun dir => r.write dir true)
  IO.println (r.result file prove verbose)
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println version; return 0
  if args == ["--help"] then IO.println usage; return 0
  let mode :: rest := args | IO.eprintln usage; return 2
  if mode == "migrate" then
    let [oldFile,mapFile,newFile] := rest | IO.eprintln usage; return 2
    try
      Migration.run oldFile mapFile newFile
      return 0
    catch e => return ← Diagnostic.failure mapFile e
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
    catch e => return ← Diagnostic.failure file e
  let verbose := rest.contains "--verbose"
  if verbose && !["check","prove"].contains mode then IO.eprintln usage; return 2
  let (out, files) := match rest.erase "--verbose" with
    | "--out" :: dir :: files => (some (System.FilePath.mk dir), files)
    | files => (none, files)
  if mode == "replay" then
    let [file,config,log] := files | IO.eprintln usage; return 2
    try return ← Recorded.run file config log out
    catch e => return ← Diagnostic.failure file e
  if !["parse","check","prove","generate"].contains mode || files.isEmpty ||
      files.any (·.startsWith "--") ||
      (mode == "parse" && out.isSome) || (mode == "generate" && (out.isNone || files.length != 1)) then
    IO.eprintln usage
    return 2
  let mut exitCode := 0
  for file in files do
    try
      let source ← readSource file
      let code ← Diagnostic.withSource file source (runFile mode file source out verbose)
      exitCode := max exitCode code
    catch e =>
      exitCode := max exitCode (← Diagnostic.failure file e)
  return exitCode
