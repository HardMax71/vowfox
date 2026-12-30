import Fox.Check.Artifacts
import Fox.Application.Flow
import Fox.Application.Prepared
import Fox.Codegen.Original
import Fox.Flow.Review
import Fox.Migration
import Fox.CLI.Cases
import Fox.CLI.Pack
import Fox.CLI.Diff
import Fox.CLI.FlowReplay

open Fox Fox.CLI
open Lean (toJson Json)

private def version := "Vowfox development"

private def usage := "./vowfox parse FILE.fox ...
./vowfox check [--strict] [--verbose] [--out DIR] FILE.fox|DIR|- ...
./vowfox prove [--allow-partial | --strict] [--verbose] [--out DIR] FILE.fox ...
./vowfox verify [--allow-partial | --strict] FILE.fox CERTIFICATE.lean|APP.py|APP.scala|APP.rs
./vowfox migrate BEFORE.fox MAP.fox AFTER.fox
./vowfox replay [--strict | --exact] [--coverage] [--out DIR | --repro DIR [--redact]] FILE.fox MAP.json LOG.jsonl
./vowfox generate [--allow-partial | --strict] [--target lean|python|scala|rust|all] --out DIR FILE.fox
./vowfox extract [--against FILE.fox] FILE.lean|APP.py|APP.scala|APP.rs
./vowfox extract --original [--out DIR] APP.proof.lean
./vowfox decide [--explain] [--batch] FILE.fox --input REQUEST|-
./vowfox pack FILE.fox [--proof CERTIFICATE.lean] [--against FILE.turn]
./vowfox diff BEFORE.fox AFTER.fox
./vowfox cases FILE.fox

Add --json for one JSON object per input file. Read a process or flow
from stdin with parse - or check -. Resolve imports in the current directory.

check explores the written rules. prove also checks a Lean certificate.
prove, generate and verify require complete coverage, including flow participants.
Use --allow-partial to certify only the written requirements. verify rechecks
saved evidence against current files without Z3. For check, --strict requires
complete coverage. For replay, --strict rejects excluded cases.
--exact also requires specific outcomes and explicit request lists."

private def requireCoverage (sink : Diagnostic.Sink) (info : Json) (file : String) (issues : List String) (allow : Bool) : IO Unit := do
  unless issues.isEmpty do
    let help := if allow then ["help: use --allow-partial to certify just the written requirements"] else []
    let title := if issues.all (·.contains "inconclusive") then "inconclusive[coverage]" else "error[coverage]"
    Diagnostic.fail sink (Diagnostic.render (Diagnostic.source file "") (title ++ ": " ++ issues.head!)
      0 "" "" (issues.tail!.take 4 ++ help) [("report",info)])

private def applicationProof (library : String) :=
  (library.dropEnd 5).toString ++ ".proof.lean"

private def runFile (mode file source : String) (out : Option System.FilePath)
    (verbose strict partialOK : Bool) (sink : Diagnostic.Sink) (artifact : Option System.FilePath := none)
    (requested : List Codegen.Target := []) : IO CLI.Result := do
  let native := artifact.bind Codegen.targetOf
  let requested := if native.isSome then native.toList else requested
  let saved := if native.isSome then artifact.map (·.withExtension "proof.lean") else artifact
  if mode == "parse" then
    let n ← IO.ofExcept (Parser.parse source)
    return {text := s!"ok  {file}  ({n.kind} syntax)", details := Json.mkObj [("kind",toJson (if n.kind == "unit" then "process" else n.kind))]}
  let dir := (System.FilePath.mk file).parent.getD "."
  let prove := mode != "check"
  let gate := strict || (prove && !partialOK)
  let application := saved.any (·.toString.endsWith ".proof.lean")
  let verified := fun (path : System.FilePath) => s!"\n  verified {path} against current source and dependencies"
  let generated := fun (name : String) => s!"\n  generated {name}, verified recovery and proof"
  let doc ← IO.ofExcept (Parser.parse source)
  if doc.kind == "migration" then throw <| IO.userError "unsupported standalone migration, use ./vowfox migrate BEFORE.fox MAP.fox AFTER.fox"
  if doc.kind == "library" then throw <| IO.userError "check a process that imports this library"
  if doc.kind == "flow" then
    unless requested.isEmpty do
      throw <| IO.userError "native targets require a single process, use --target lean for linked flows"
    let v ← Flow.analyzeFile dir source file (saved.map fun path => path.parent.getD ".") sink
    let missing := if v.checks.isEmpty then ["no flow assertions were written"] else []
    let issues := missing ++ v.participants.flatMap fun (name,r) =>
      r.coverageIssues.map fun issue => s!"{name}: {issue}"
    let info := flowInfo v issues
    if gate then requireCoverage sink info file issues (!strict)
    let mut detail := ""
    if let some cert := saved then
      Artifacts.verify cert fun tmp => do
        if application then return applicationProof (← Application.writeFlow tmp v false)
        v.write tmp true false
        return v.name ++ "-Flow.lean"
      detail := verified cert
    else if mode == "generate" then
      detail := generated (← Application.writeFlow out.get! v)
    else if let some dest := out then v.writeReviewed dest prove
    else if prove then IO.FS.withTempDir (fun dest => v.write dest true false)
    let status := if !issues.isEmpty then (if prove then "partial proof" else "partial")
      else if prove then "proved flow" else "ok"
    let counts := (Flow.sizes v.checks).map fun k =>
      let n := v.checks.countP (·.1 == k)
      s!"{Diagnostic.quantity n "assertion"} for {Diagnostic.quantity k "case"}"
    let scope := if counts.isEmpty then "0 assertions" else String.intercalate ", " counts
    let mut lines := #[s!"{status}  {file}  ({scope})"]
    for issue in issues do lines := lines.push ("warning: " ++ issue)
    lines := lines.push "  Only successful batches count. No fairness assumed."
    for (name,path,inlets) in v.openInputs do
      let inputs := if inlets.isEmpty then "none" else String.intercalate ", " inlets
      lines := lines.push s!"  {name} is the flow {path}. Open inputs: {inputs}"
    for (path,checks) in v.leftOut do
      lines := lines.push s!"  Not carried over from {path}: {String.intercalate ", " checks}"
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
      if v.numeric.isSome then
        lines := lines.push "  Numeric intervals cover all accepted amounts, including matches with saved values."
      for g in v.graphs do
        lines := lines.push s!"  {Diagnostic.quantity g.size "case"}, {Diagnostic.quantity g.nodes.size "reachable configuration"}"
    return {text := String.intercalate "\n" lines.toList ++ detail, status := CLI.status issues prove,
            details := info.setObjVal! "certified" (toJson prove)}
  let input ← loadSnapshot dir source
  unless requested.isEmpty do IO.ofExcept (Codegen.checkInput input)
  let r ← analyzeSnapshot input file saved sink
  let info := processInfo r
  if gate then requireCoverage sink info file r.coverageIssues (!strict)
  let result := fun (text : String) => CLI.Result.mk text (info.setObjVal! "certified" (toJson prove))
    0 (CLI.status r.coverageIssues prove) #[] ""
  let summary := r.result file prove verbose
  unless requested.isEmpty do
    let names := requested.flatMap fun t =>
      t.files (Generate.moduleName r.program) ++ [t.testName r.program]
    let verb ← if let some path := artifact then do
        Artifacts.verify path (companions := names.tail) fun tmp => do
          discard <| Codegen.writeReport tmp r requested
          return names.head!
        pure "verified"
      else do
        discard <| Codegen.writeReport out.get! r requested
        pure "generated"
    let scope := "Lean checked the companion. " ++ (if artifact.isSome then
      "The generated files match. Run the tests in the target language."
      else "Run the generated tests in the target language.")
    let details := info.mergeObj (Json.mkObj [("targets",toJson (requested.map (·.name))),
      ("artifacts",toJson names),("certified",toJson false),("leanCertified",toJson true),
      ("nativeCheck",toJson "regeneration")])
    let status := if r.coverageIssues.isEmpty then verb else "partial"
    return {text := summary ++ s!"\n  {verb} {Codegen.comma names}\n  {scope}",details,status}
  if let some cert := saved then
    Artifacts.verify cert fun tmp => do
      if application then return applicationProof (← Application.writeReport tmp r)
      r.writeProof tmp
    return result (summary ++ verified cert)
  if mode == "generate" then return result (summary ++ generated (← Application.writeReport out.get! r))
  if let some dir := out then r.write dir prove
  else if prove then IO.FS.withTempDir (fun dir => discard <| r.writeProof dir)
  return result summary

private def help (mode : String) : String :=
  let synopsis := ((usage.splitOn "\n").find? (·.startsWith ("./vowfox " ++ mode ++ " "))).getD usage
  let detail := match mode with
    | "check" => "Directories include processes and flows recursively. Use --strict for complete coverage.\nExample: ./vowfox check --strict --json examples/dispatch"
    | "replay" => "Use --strict to reject exclusions. --exact also requires a concrete outcome and requests on every event. --coverage lists untested branches per process or flow participant.\n--repro writes failing cases, mapping and source to a new directory. --redact replaces log identifiers only.\nExample: ./vowfox replay --exact examples/limit.fox examples/replay/limit.json examples/replay/limit.jsonl"
    | "decide" => "Supply state, fields, event and ageMs for timed states. Use wake to poll a timer. --explain identifies the rules and contracts for each answer. --batch reads independent JSON lines and returns one result per line.\nExample: echo '{\"state\":\"Waiting\",\"ageMs\":300001,\"event\":\"AI.Answer\"}' | ./vowfox decide examples/handoff.fox --input -"
    | "diff" => "Compare one-step decisions, contracts and deadlines. Exit 1 for a change, 3 if inconclusive. No certificate is generated."
    | "cases" => "Print test cases for a service you wrote yourself.\nExample: ./vowfox cases examples/refund.fox > refund.cases.json"
    | "pack" => "Check full coverage and print a data artifact for vowfox-run. Use --proof to recheck a source certificate and --against to compare a saved plan byte for byte. Only single processes supported by decide can be packed.\nExample: ./vowfox pack examples/refund.fox > refund.turn"
    | "parse" => "Check syntax only. Use - for stdin."
    | "verify" => "Have Lean recheck saved evidence without Z3. Pass a native core to compare its bytes, the files next to it and the Lean pair."
    | "prove" => "Have Lean check all obligations. Use --out to keep the certificate."
    | "generate" => "Generate a Lean application and check its proof. Native targets add standalone process code and tests in a fresh directory. Use all to emit all three."
    | "extract" => "Recover rules from a generated Lean application or a frozen native file. Add --against to compare with the current source. Use --original [--out DIR] APP.proof.lean for exact input files."
    | "migrate" => "Check a state and field rename against the two processes."
    | _ => ""
  synopsis ++ "\n" ++ detail ++ "\nAdd --json for structured results."

private def printResult (mode file : String) (json : Bool) (result : CLI.Result) : IO UInt32 := do
  if json then
    IO.println (((result.json file).setObjVal! "command" (toJson mode)).compress)
  else
    unless result.text.isEmpty do
      if mode == "extract" then IO.print result.text else IO.println result.text
    unless result.stderr.isEmpty do Diagnostic.printError result.stderr
  return result.code

private def emit (mode file : String) (json : Bool) (run : Diagnostic.Sink → IO CLI.Result) : IO UInt32 := do
  printResult mode file json (← capture file run)

private def decisions (file request : String) (batch explain json : Bool) : IO UInt32 := do
  let print := printResult "decide" file (json || batch)
  let prepared ← attempt file fun sink => do
    let r ← checkedProcess file sink
    requireCoverage sink (processInfo r) file r.coverageIssues false
    let policy ← IO.ofExcept (prepareDecision r)
    if batch then return {policy with machine := Prepared.machine r.program}
    return policy
  match prepared with
  | .error problem => print problem
  | .ok policy =>
    let evaluate := fun (src : IO String) => capture request fun sink => do
      let data ← Diagnostic.withSource request "" (sink := sink) do
        IO.ofExcept (Json.parse (← src) >>= CLI.decide policy explain)
      return {text := data.compress,details := data}
    unless batch do return ← print (← evaluate (inputText request))
    let stream ← attempt request fun _ => do
      if request == "-" then return ← IO.getStdin
      return IO.FS.Stream.ofHandle (← IO.FS.Handle.mk request .read)
    match stream with
    | .error problem => print problem
    | .ok input =>
      let mut n := 0
      let mut code : UInt32 := 0
      repeat
        match ← attempt request (fun _ => input.getLine) with
        | .error problem => return max code (← print problem)
        | .ok line =>
          if line.isEmpty then break
          n := n+1
          let row ← evaluate (pure line)
          let result := {row with details := row.details.setObjVal! "inputLine" (toJson n)}
          code := max code (← print result)
          (← IO.getStdout).flush
      if n == 0 then
        return ← print (← capture request fun _ => throw (IO.userError "empty decision batch"))
      return code

private def badArgs (json : Bool) (mode := "") : IO UInt32 := do
  let msg := help mode
  if json then
    let r : CLI.Result := {text := "",code := 2,status := "invalid",
                             errors := #[Json.mkObj [("code",toJson "usage"),("message",toJson msg)]]}
    IO.println (((r.json "").setObjVal! "command" (toJson mode)).compress)
  else IO.eprintln msg
  return 2

private def commands := ["parse","check","prove","generate","verify","extract","migrate","replay","diff","decide","cases","pack"]

private def execute (args : List String) (json : Bool) : IO UInt32 := do
  let mode :: rest := args | return ← badArgs json
  let usageError := badArgs json mode
  let output := emit mode
  if mode == "migrate" then
    let [oldFile,mapFile,newFile] := rest | return ← usageError
    return ← output mapFile json fun sink => do
      let text ← Migration.run oldFile mapFile newFile sink
      return {text, details := Json.mkObj [("summary",toJson text)]}
  if mode == "extract" then
    if let "--original" :: args := rest then
      let (out, files) := match args with
        | ["--out", dir, file] => (some (System.FilePath.mk dir), [file])
        | files => (none, files)
      let [file] := files | return ← usageError
      if file.startsWith "--" || out.any (·.toString.startsWith "--") then return ← usageError
      return ← output file json fun _ => do
        let input ← Codegen.original file
        let inputs ← IO.ofExcept (Codegen.originalFiles input)
        if let some dir := out then
          Codegen.publish dir fun tmp => do
            for (name, data) in inputs do IO.FS.writeFile (tmp / name) data
        let details := Json.mkObj [("source",toJson input.source),("files",Json.mkObj
          (inputs.map fun (name, data) => (name,toJson data)))]
        return {text := if out.isSome then "" else input.source, details}
    let (against, files) := match rest with
      | ["--against", src, file] => (some src, [file])
      | [file] => (none, [file])
      | _ => (none, [])
    let [file] := files | return ← usageError
    return ← output file json fun _ => do
      let text ← if let some t := Codegen.targetOf file then do
          let src ← against.mapM fun (f : String) => do
            loadSnapshot ((System.FilePath.mk f).parent.getD ".") (← readSource f)
          IO.ofExcept (Codegen.extract t (← Codegen.readFiles t file) src)
        else Application.extractFile (← readSource file) against
      return {text, details := Json.mkObj [("source",toJson text)]}
  if mode == "diff" then
    let [oldFile,newFile] := rest | return ← usageError
    if rest.any (·.startsWith "--") || rest.count "-" > 1 then return ← usageError
    return ← output newFile json fun sink => do
      let before ← checkedProcess oldFile sink
      let after ← checkedProcess newFile sink
      let changes ← Diff.compareReports before after
      let changed := !changes.isEmpty
      let decisions := if changes.any (·.kind == "schema") then "not_compared"
        else if changes.any (·.kind == "decision") then "different" else "same"
      let summary := if changed && decisions == "same" then
          ["The two handlers give the same answers on all shared typed routes."] else []
      let text := if changed then String.intercalate "\n" (changes.toList.map (·.text) ++ summary)
        else "No changes in typed decisions, timers, undo eligibility or declared requirements."
      return {text, code := if changed then 1 else 0
              status := if changed then "changed" else "unchanged"
              details := Json.mkObj [("beforeFile",toJson oldFile),("changes",.arr (changes.map (·.details))),
                ("scope",toJson "typed steps"),("sharedRouteDecisions",toJson decisions),("certified",toJson false)]}
  if mode == "pack" then
    let some (file, proof, against) := (match rest with
      | [file] => some (file, none, none)
      | [file,"--proof",path] => some (file, some path, none)
      | [file,"--against",plan] => some (file, none, some plan)
      | [file,"--proof",path,"--against",plan]
      | [file,"--against",plan,"--proof",path] => some (file, some path, some plan)
      | _ => none) | return ← usageError
    if file.startsWith "--" || (proof.toList ++ against.toList).any (·.startsWith "--") then
      return ← usageError
    let proof := proof.map System.FilePath.mk
    return ← output file json fun sink => do
      let src ← inputText file
      Diagnostic.withSource file src (sink := sink) do
        let doc ← IO.ofExcept (Parser.parse src)
        unless doc.kind == "unit" do throw <| IO.userError "pack requires a single process"
        let snap ← loadSnapshot ((System.FilePath.mk file).parent.getD ".") src
        let r ← analyzeSnapshot snap file proof sink
        requireCoverage sink (processInfo r) file r.coverageIssues false
        let policy ← IO.ofExcept (prepareDecision r)
        if let some path := proof then Artifacts.verify path r.writeProof
        let data ← IO.ofExcept (Pack.exportPolicy policy)
        if let some plan := against then
          unless (← IO.FS.readBinFile plan) == (data.compress ++ "\n").toUTF8 do
            throw <| IO.userError s!"saved plan {plan} differs from the checked process"
          let details := Json.mkObj [("artifact",toJson plan), ("sourceCertified",toJson proof.isSome),
            ("certified",toJson false), ("comparison",toJson "bytes")]
          return {text := s!"matched  {plan}  ({r.program.name})", status := "matched", details}
        return {text := data.compress, details := Json.mkObj [
          ("plan",data), ("sourceCertified",toJson proof.isSome), ("certified",toJson false)]}
  if mode == "cases" then
    let [file] := rest | return ← usageError
    if file.startsWith "--" then return ← usageError
    return ← output file json fun sink => do
      let r ← checkedProcess file sink
      requireCoverage sink (processInfo r) file r.coverageIssues false
      let details ← IO.ofExcept (Cases.export r)
      return {text := details.pretty, details}
  if mode == "decide" then
    let [file,"--input",request] := (rest.erase "--explain").erase "--batch" | return ← usageError
    if (file == "-" && request == "-") || file.startsWith "--" || request.startsWith "--" then
      return ← usageError
    return ← decisions file request (rest.contains "--batch") (rest.contains "--explain") json
  let coverage := rest.contains "--coverage"
  if coverage && mode != "replay" then return ← usageError
  let rest := rest.erase "--coverage"
  let strict := rest.contains "--strict"
  let exact := rest.contains "--exact"
  let partialOK := rest.contains "--allow-partial"
  let certified := ["prove","generate","verify"].contains mode
  if (strict && !certified && !["check","replay"].contains mode) ||
      (partialOK && (!certified || strict)) || (exact && mode != "replay") then return ← usageError
  let rest := ((rest.erase "--strict").erase "--allow-partial").erase "--exact"
  if mode == "verify" then
    let [file,cert] := rest | return ← usageError
    if rest.any (·.startsWith "--") then return ← usageError
    return ← output file json fun sink => do
      let source ← readSource file
      Diagnostic.withSource file source (runFile mode file source none false strict partialOK sink (some cert)) sink
  let (requested, rest) ← if rest.contains "--target" then do
      if mode != "generate" || rest.count "--target" != 1 then return ← usageError
      let i := rest.idxOf "--target"
      let some name := rest[i+1]? | return ← usageError
      let some ts := Codegen.select name | return ← usageError
      pure (ts, rest.take i ++ rest.drop (i+2))
    else pure ([], rest)
  let verbose := rest.contains "--verbose"
  if verbose && !["check","prove"].contains mode then return ← usageError
  let redact := rest.contains "--redact"
  let (repro,rest) := match rest.erase "--redact" with
    | "--repro" :: dir :: files => (some ({dir := dir,redact} : Repro.Options),files)
    | files => (none, files)
  if (redact && repro.isNone) || (repro.isSome && mode != "replay") ||
      repro.any (fun o => o.dir.toString.isEmpty || o.dir.toString.startsWith "--") then return ← usageError
  let (out, files) := match rest.erase "--verbose" with
    | "--out" :: dir :: files => (some (System.FilePath.mk dir), files)
    | files => (none, files)
  if files.any (·.startsWith "--") || out.any (·.toString.startsWith "--") then return ← usageError
  if mode == "replay" then
    if repro.isSome && out.isSome then return ← usageError
    let [file,config,log] := files | return ← usageError
    return ← output file json fun sink => do
      let source ← readSource file
      if (Parser.parse source).toOption.any (·.kind == "flow") then
        if out.isSome then throw <| IO.userError "unsupported --out for linked flow replay"
        let v ← Diagnostic.withSource file source (sink := sink) do
          Flow.analyzeFile ((System.FilePath.mk file).parent.getD ".") source file (sink := sink)
        return ← FlowReplay.replay v config log exact coverage sink repro
      return replayResult (← Recorded.compareLog file config log out strict exact sink (some source) coverage repro)
  if !["parse","check","prove","generate"].contains mode || files.isEmpty ||
      (mode == "parse" && out.isSome) || (mode == "generate" && (out.isNone || files.length != 1)) ||
      files.count "-" > 1 || (files.contains "-" && !["parse","check"].contains mode) then
    return ← usageError
  let mut exitCode : UInt32 := 0
  for path in files do
    let dir := System.FilePath.mk path
    let scan := mode == "check" && (← dir.isDir)
    let entries ← if scan then discover dir else pure [path]
    if entries.isEmpty then
      let code ← output path json fun _ => throw <| IO.userError "no processes or flows found"
      exitCode := max exitCode code
    for file in entries do
      let code ← output file json fun sink => do
        let run := fun dest => do
          let source ← inputText file
          Diagnostic.withSource file source (runFile mode file source dest verbose strict partialOK sink none requested) sink
        match out with
        | none => run none
        | some dest =>
          let dest := if scan then dest / toString (hash file) else dest
          if !requested.isEmpty then Codegen.publish dest (fun tmp => run (some tmp))
          else Artifacts.update dest file (mode == "generate") (fun tmp => run (some tmp))
      exitCode := max exitCode code
  return exitCode

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println version; return 0
  if args == ["--help"] then IO.println usage; return 0
  if let [mode,"--help"] := args then
    if commands.contains mode then IO.println (help mode); return 0
  let json := args.contains "--json"
  let args := args.erase "--json"
  if args.contains "--json" then return ← badArgs json
  try execute args json
  catch err => emit (args.headD "") "" json (fun _ => throw err)
