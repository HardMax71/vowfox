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

private def version := "Vowfox development"

private def usage := "./vow parse FILE.vow ...
./vow check [--strict] [--verbose] [--out DIR] FILE.vow ...
./vow prove [--allow-partial | --strict] [--verbose] [--out DIR] FILE.vow ...
./vow verify FILE.vow CERTIFICATE.lean
./vow migrate BEFORE.vow MAP.vow AFTER.vow
./vow replay [--strict] [--out DIR] FILE.vow MAP.json LOG.jsonl
./vow generate --out DIR FILE.vow
./vow extract [--against FILE.vow] FILE.lean

check explores the written rules. prove also checks a Lean certificate.
prove requires complete step coverage or a flow assertion. Use --allow-partial
to certify only the written requirements. --strict checks coverage in every
participant too. For replay, --strict rejects excluded cases."

private def requireCoverage (file : String) (issues : List String) (allow : Bool) : IO Unit := do
  unless issues.isEmpty do
    let help := if allow then ["help: use --allow-partial to certify just the written requirements"] else []
    let title := if issues.all (·.contains "inconclusive") then "inconclusive[coverage]" else "error[coverage]"
    throw <| IO.userError (Diagnostic.render (Diagnostic.source file "") (title ++ ": " ++ issues.head!)
      0 "" "" (issues.tail!.take 4 ++ help))

private def runFile (mode file source : String) (out : Option System.FilePath)
    (verbose strict partialOK : Bool) : IO String := do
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
    let missing := if v.checks.isEmpty then ["no flow assertions were written"] else []
    let participants := v.participants.filterMap fun (name,r) =>
      r.coverageIssues.head?.map fun issue => s!"{name}: {issue}"
    if strict || (prove && !partialOK) then
      requireCoverage file (missing ++ if strict then participants else []) (!strict)
    if let some dest := out then v.writeReviewed dest prove
    else if prove then IO.FS.withTempDir (fun dest => v.write dest true)
    let status := if v.checks.isEmpty then (if prove then "partial proof" else "partial")
      else if prove then "proved flow" else "ok"
    let counts := (Flow.sizes v.checks).map fun k =>
      let n := v.checks.countP (·.1 == k)
      s!"{Diagnostic.quantity n "assertion"} for {Diagnostic.quantity k "case"}"
    let mut lines := #[s!"{status}  {file}  ({String.intercalate ", " counts})"]
    for issue in missing ++ participants do lines := lines.push ("warning: " ++ issue)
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
  if strict || (prove && !partialOK) then requireCoverage file r.coverageIssues (!strict)
  if let some dir := out then r.write dir prove
  else if prove then IO.FS.withTempDir (fun dir => r.write dir true)
  return r.result file prove verbose

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println version; return 0
  if args == ["--help"] || (args.length == 2 && args[1]? == some "--help" &&
      ["check","prove","generate","parse","extract","replay","verify","migrate"].contains args.head!) then IO.println usage; return 0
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
  let strict := rest.contains "--strict"
  let partialOK := rest.contains "--allow-partial"
  if (strict && !["check","prove","replay"].contains mode) || (partialOK && (mode != "prove" || strict)) then
    IO.eprintln usage
    return 2
  let rest := (rest.erase "--strict").erase "--allow-partial"
  let verbose := rest.contains "--verbose"
  if verbose && !["check","prove"].contains mode then IO.eprintln usage; return 2
  let (out, files) := match rest.erase "--verbose" with
    | "--out" :: dir :: files => (some (System.FilePath.mk dir), files)
    | files => (none, files)
  if mode == "replay" then
    let [file,config,log] := files | IO.eprintln usage; return 2
    try return ← Recorded.run file config log out strict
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
        Diagnostic.withSource file source (runFile mode file source dest verbose strict partialOK)
      let result ← match out with
        | none => run none
        | some dir => Artifacts.update dir file (mode == "generate") (fun tmp => run (some tmp))
      IO.println result
    catch e =>
      exitCode := max exitCode (← Diagnostic.failure file e)
  return exitCode
