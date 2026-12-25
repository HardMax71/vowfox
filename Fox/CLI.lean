import Fox.Check.Artifacts
import Fox.Application.Flow
import Fox.Flow.Review
import Fox.Migration
import Fox.Recorded
-- The certificates and generated libraries import these modules directly.
import Fox.Application.Audit
import Fox.ExtensionProof
import Fox.Timed

open Fox

private def version := "Vowfox v0.0.1-alpha"

private def usage := "./vow parse FILE.vow ...
./vow (check|prove) [--verbose] [--out DIR] FILE.vow ...
./vow verify FILE.vow CERTIFICATE.lean
./vow migrate BEFORE.vow MAP.vow AFTER.vow
./vow replay [--out DIR] FILE.vow MAP.json LOG.jsonl
./vow generate --out DIR FILE.vow
./vow extract [--against FILE.vow] FILE.lean"

private def runFile (mode file source : String) (out : Option System.FilePath)
    (verbose : Bool) : IO String := do
  if mode == "generate" then
    let some dest := out | throw (IO.userError "generate requires --out DIR")
    let name ← Application.generate dest source file
    return s!"ok  {file}  (generated {name}, verified recovery and proof)"
  if mode == "parse" then
    let n ← IO.ofExcept (Parser.parse source)
    return s!"ok  {file}  ({n.kind} syntax)"
  let dir := (System.FilePath.mk file).parent.getD "."
  let prove := mode == "prove"
  let doc ← IO.ofExcept (Parser.parse source)
  if doc.kind == "migration" then throw <| IO.userError "unsupported standalone migration, use ./vow migrate BEFORE.vow MAP.vow AFTER.vow"
  if doc.kind == "library" then throw <| IO.userError "check a process that imports this library"
  if doc.kind == "flow" then
    let v ← Flow.analyzeFile dir source file
    if let some dest := out then v.writeReviewed dest prove
    else if prove then IO.FS.withTempDir (fun dest => v.write dest true)
    let status := if prove then "proved" else "ok"
    let counts := (Flow.sizes v.checks).map fun k =>
      let n := v.checks.countP (·.1 == k)
      s!"{Diagnostic.quantity n "assertion"} for {Diagnostic.quantity k "case"}"
    let mut lines := #[s!"{status}  {file}  ({String.intercalate ", " counts})"]
    if v.checks.isEmpty then lines := lines.push "warning: no flow assertions were written"
    lines := lines.push "  Only successful batches count. No fairness assumed."
    if verbose then
      lines := lines.push s!"  {String.intercalate ", " v.inlets}"
      let queries := Flow.queries v.model v.checks
      let reductions := (v.checks.zip queries).filterMap fun ((n,a),(k,_)) =>
        if k == n then none else some (Flow.cutoffSummary a n k)
      for summary in reductions.eraseDups do lines := lines.push ("  " ++ summary)
      if let some tables := v.zones then
        for k in Flow.sizes queries do
          let some (_,cs) := tables.find? (·.1 == Flow.Zone.width v.model k) | continue
          let scope := if Flow.Zone.factored v.model k then " per case"
            else if (Flow.Zone.symmetry queries k).isSome then " after symmetry reduction" else ""
          lines := lines.push s!"  {Diagnostic.quantity k "case"}, clock zones over {Diagnostic.quantity cs.size "control state"}{scope}"
      for g in v.graphs do
        lines := lines.push s!"  {Diagnostic.quantity g.size "case"}, {Diagnostic.quantity g.nodes.size "reachable configuration"}"
    return String.intercalate "\n" lines.toList
  let r ← analyzeSnapshot (← loadSnapshot dir source) file
  if let some dir := out then r.write dir prove
  else if prove then IO.FS.withTempDir (fun dir => r.write dir true)
  return r.result file prove verbose

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println version; return 0
  if args == ["--help"] then IO.println usage; return 0
  let mode :: rest := args | IO.eprintln usage; return 2
  if mode == "verify" then
    let [file,cert] := rest | IO.eprintln usage; return 2
    try
      let source ← readSource file
      let dir := (System.FilePath.mk file).parent.getD "."
      Artifacts.verify cert fun tmp => do
        if cert.endsWith ".proof.lean" then
          let library ← Application.generate tmp source file
          return (library.dropEnd 5).toString ++ ".proof.lean"
        if (← IO.ofExcept (Parser.parse source)).kind == "flow" then
          let v ← Flow.analyzeFile dir source file
          v.write tmp true
          return v.name ++ "-Flow.lean"
        let r ← analyzeSnapshot (← loadSnapshot dir source) file
        r.write tmp true
        return r.program.name.replace "." "_" ++ ".lean"
      IO.println s!"verified  {cert}  (current source and dependencies)"
      return 0
    catch e => return ← Diagnostic.failure file e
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
      IO.print (← Application.extractFile (← readSource file) against)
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
  let mut exitCode : UInt32 := 0
  for file in files do
    try
      let run := fun dest => do
        let source ← readSource file
        Diagnostic.withSource file source (runFile mode file source dest verbose)
      let result ← match out with
        | none => run none
        | some dir => Artifacts.update dir file (mode == "generate") (fun tmp => run (some tmp))
      IO.println result
    catch e =>
      exitCode := max exitCode (← Diagnostic.failure file e)
  return exitCode
