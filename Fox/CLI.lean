import Lean.Util.Path
import Fox.Check.Artifacts
import Fox.Decision.Baseline
import Fox.Application.Flow
import Fox.Application.Prepared
import Fox.Application.Original
import Fox.Flow.Review
import Fox.Migration
import Fox.CLI.Cases
import Fox.CLI.Ask
import Fox.CLI.Pack
import Fox.CLI.Interface
import Fox.CLI.LiveReview
import Fox.CLI.ReviewCertificate
import Fox.CLI.LiveLayout
import Fox.CLI.FlowReplay
import Fox.CLI.History

open Fox Fox.CLI
open Lean (toJson Json)

private def version := "Vowfox development"

private def usage := "./vowfox parse FILE.fox ...
./vowfox check [--strict] [--verbose] [--out DIR] FILE.fox|DIR|- ...
./vowfox check --against APPROVED.fox CANDIDATE.fox
./vowfox prove [--allow-partial | --strict] [--verbose] [--out DIR] FILE.fox ...
./vowfox verify [--allow-partial | --strict] FILE.fox CERTIFICATE.lean
./vowfox recertify --out DIR FILE.fox OLD.lean
./vowfox migrate BEFORE.fox MAP.fox AFTER.fox
./vowfox migrate --review SNAPSHOT.json|- [--against SOURCE.json] [--entitlements RIGHTS.fox | --map MAP.fox] BEFORE.fox AFTER.fox
./vowfox migrate --json --review SNAPSHOT.json|- [--against SOURCE.json] --certificate BEFORE.fox AFTER.fox
./vowfox migrate --verify-review SNAPSHOT.json [--against SOURCE.json] CERTIFICATE.json BEFORE.turn AFTER.turn
./vowfox replay --history FILE.fox HISTORY.json|-
./vowfox replay [--strict | --exact] [--coverage] [--out DIR | --repro DIR [--redact]] FILE.fox MAP.json LOG.jsonl
./vowfox generate [--allow-partial | --strict] --out DIR FILE.fox
./vowfox extract [--against FILE.fox] FILE.lean
./vowfox extract --original [--out DIR] APP.proof.lean
./vowfox decide [--explain] [--batch] FILE.fox --input REQUEST|-
./vowfox pack FILE.fox [--proof CERTIFICATE.lean] [--against FILE.turn]
./vowfox describe [--proof CERTIFICATE.lean] FILE.turn | --source FILE.fox
./vowfox run [--ready] [--proof CERTIFICATE.lean] FILE.turn
./vowfox ask --input PANEL.jsonl|- FIRST.fox SECOND.fox ...
./vowfox ask --auto [--input PANEL.jsonl|-] FIRST.fox SECOND.fox ...
./vowfox diff [--exact] BEFORE.fox AFTER.fox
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

private def flowIssues (v : Flow.Verification) : List String :=
  let missing := if v.checks.isEmpty then ["no flow assertions were written"] else []
  missing ++ v.participants.flatMap fun (name,r) =>
    r.coverageIssues.map fun issue => s!"{name}: {issue}"

private def runFile (mode file source : String) (out : Option System.FilePath)
    (verbose strict partialOK : Bool) (sink : Diagnostic.Sink) (saved : Option System.FilePath := none) : IO CLI.Result := do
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
    let v ← Flow.analyzeFile dir source file (saved.map fun path => path.parent.getD ".") sink
    let issues := flowIssues v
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
      for (name,checks) in v.inheritedChecks do
        for claim in checks do lines := lines.push s!"  Carried from {name}: {claim}"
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
  let r ← analyzeSnapshot input file saved sink
  let info := processInfo r
  if gate then requireCoverage sink info file r.coverageIssues (!strict)
  let result := fun (text : String) => CLI.Result.mk text (info.setObjVal! "certified" (toJson prove))
    0 (CLI.status r.coverageIssues prove) #[] ""
  let summary := r.result file prove verbose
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
  let lines := (usage.splitOn "\n").filter (·.startsWith ("./vowfox " ++ mode ++ " "))
  let synopsis := if lines.isEmpty then usage else String.intercalate "\n" lines
  let detail := match mode with
    | "check" => "Directories include processes and flows recursively. Use --strict for complete coverage. Use --against to strictly check both editions and require unchanged obligations.\nExample: ./vowfox check --strict --json examples/dispatch"
    | "replay" => "Use --history for complete calls with uncertain timing on an ordinary case or a batch of independent cases. Add --json for matching and contrary schedules.\nUse --strict to reject exclusions. --exact also requires a concrete outcome and requests on every event. --coverage lists untested branches per process or flow participant.\n--repro writes failing cases, mapping and source to a new directory. --redact replaces log identifiers only.\nExample: ./vowfox replay --exact examples/limit.fox examples/replay/limit.json examples/replay/limit.jsonl"
    | "decide" => "Supply state, fields, event and ageMs for timed states. For bounded elapsed time use ageRangeMs with min and max. For journals and flows use history or checkpoint. Supply scope with edition and caseId (journal) or populationId (flow) to receive or resume a checkpoint. Use wake to poll a timer. --explain identifies rules for ordinary processes. --batch reads independent JSON lines and returns one result per line.\nExample: echo '{\"state\":\"Waiting\",\"ageMs\":300001,\"event\":\"AI.Answer\"}' | ./vowfox decide examples/handoff.fox --input -"
    | "ask" => "Compare 2 to 8 checked policies on at most 128 independent JSON lines. Use --auto to generate questions. Supply request with optional observed (complete reply) or confirmed facts and provenance. Choose the next question to minimise the worst-case count on this panel. Exit 1 for conflicting evidence, 3 if remaining candidates cannot be distinguished."
    | "diff" => "Compare process decisions, contracts and deadlines, or search for a distinguishing execution of two checked flows. Exit 1 for a change, 3 if inconclusive. A bounded search never certifies equivalence. With --exact check typed executions from fresh by finite closure, symbolic guards with integer bounds, child substitution, case closure, linked or journal decision agreement or bound model equality. Requires full coverage. Review contracts and migrations separately."
    | "cases" => "Print test cases for a service you wrote yourself.\nExample: ./vowfox cases examples/refund.fox > refund.cases.json"
    | "pack" => "Bundle the source and dependencies after a strict check. Use --proof to recheck a source certificate and --against to compare a saved plan byte for byte.\nExample: ./vowfox pack examples/refund.fox > refund.turn"
    | "describe" => "Show the wire format, typed public events, states, requests, wake times and scope. Use --source for a strict source check. This inventory does not say which calls can succeed now."
    | "run" => "Load an approved bundle once. The vowfox.jsonl/1 protocol reads one UTF-8 JSON request per line on stdin and flushes one reply per line to stdout. Exit 1 at EOF if any row failed, 2 on startup failure. --proof rechecks the exact plan and its companion proofs with Lean before serving. --ready adds a startup acknowledgement."
    | "parse" => "Check syntax only. Use - for stdin."
    | "recertify" => "Rebuild a strict source certificate from saved solver evidence. Checks exact inputs and the new proof. Use verify to check the old certificate itself."
    | "verify" => "Have Lean recheck saved evidence without Z3."
    | "prove" => "Have Lean check all obligations. Use --out to keep the certificate."
    | "generate" => "Generate a Lean application and check its proof. Use pack and run for calls from other languages."
    | "extract" => "Recover rules from a generated Lean application. Add --against to compare with the current source. Use --original [--out DIR] APP.proof.lean for exact input files."
    | "migrate" => "Check a rename or review the full live population for an edition change. With --against compare the entire export with an independent roster and current snapshot. With --review use --map to apply a checked rename or reversible conversion to every ordinary case. Optional callGapMs with min and max bounds the time between calls in a mapped witness. For exact reviews, --certificate includes both source bundles and the snapshot. Protect its contents. Recheck with --verify-review and independent inputs."
    | _ => ""
  synopsis ++ "\n" ++ detail ++ (if mode == "run" then "" else "\nAdd --json for structured results.")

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

-- Keep byte verification separate from reusing an old solver transcript.
-- Never elaborate the untrusted file, even when it contains a matching snapshot.
private def sameInputs (path : System.FilePath) (source : String) (deps : List String) : IO Unit := do
  let stored ← IO.ofExcept (Original.readOriginal (← readSource path))
  unless stored.source == source && stored.libraries == deps do
    throw <| IO.userError s!"saved inputs in {path} differ from the current source or dependencies"

private def checkedFlow (dir : System.FilePath) (src file : String) (sink : Diagnostic.Sink)
    (proof : Option System.FilePath := none) : IO Flow.Verification := do
  let v ← Flow.analyzeFile dir src file (proof.map fun path => path.parent.getD ".") sink
  let issues := flowIssues v
  requireCoverage sink (flowInfo v issues) file issues false
  return v

private def comparisonInput (file : String) (sink : Diagnostic.Sink) :
    IO (Report ⊕ (String × List String × Portable.Linked.Policy)) := do
  let src ← inputText file
  let dir := (System.FilePath.mk file).parent.getD "."
  Diagnostic.withSource file src (sink := sink) do
    let doc ← IO.ofExcept (Parser.parse src)
    if doc.kind == "flow" then
      let v ← checkedFlow dir src file sink
      let .flow p ← IO.ofExcept (Portable.prepare src v.files) | throw <| IO.userError "expected flow"
      return .inr (src,v.files,p)
    let snap ← loadSnapshot dir src
    return .inl (← analyzeSnapshot snap file (sink := sink))

private def checkedInputs (file : String) (proof : Option System.FilePath) (sink : Diagnostic.Sink)
    (recertifyTo : Option System.FilePath := none) :
    IO (String × List String × String) := do
  let src ← inputText file
  let dir := (System.FilePath.mk file).parent.getD "."
  Diagnostic.withSource file src (sink := sink) do
    let doc ← IO.ofExcept (Parser.parse src)
    if doc.kind == "flow" then
      let v ← checkedFlow dir src file sink proof
      if let some path := proof then
        if let some dest := recertifyTo then
          sameInputs path src v.files
          for (_,r) in v.participants do
            let name := r.program.name.replace "." "_" ++ ".lean"
            sameInputs (path.parent.getD "." / name) r.snapshot.source r.snapshot.libraries
          Original.publish dest fun tmp => v.write tmp true false
        else
          Artifacts.verify path fun tmp => do
            v.write tmp true false
            return v.name ++ "-Flow.lean"
      return (src,v.files,v.name)
    unless doc.kind == "unit" do throw <| IO.userError "expected a process or flow"
    let snap ← loadSnapshot dir src
    let r ← analyzeSnapshot snap file proof sink
    requireCoverage sink (processInfo r) file r.coverageIssues false
    if let some path := proof then
      if let some dest := recertifyTo then
        sameInputs path src snap.libraries
        discard <| Original.publish dest r.writeProof
      else Artifacts.verify path r.writeProof
    return (src,snap.libraries,r.program.name)

-- Packaged tools pin LEAN_PATH to runtime/lib/lean in runtimeTool.
-- For a Lake build the first Fox package on the inherited path must
-- belong to this executable's build tree. A copied worker has no such root.
private def requireProofModules : IO Unit := do
  let bin ← IO.appDir
  if ← (bin / "runtime").isDir then return
  let localModules := bin / ".." / "lib" / "lean"
  let paths := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "")
  if ← localModules.isDir then
    if let some root ← Lean.SearchPath.findRootWithExt paths "olean" `Fox then
      if (← IO.FS.realPath root) == (← IO.FS.realPath localModules) then return
  throw <| IO.userError "inconclusive: no matching local proof modules. \
    Get the archive with \"-proofs\" in its name or use lake env in the matching build."

-- A certificate supplies input bytes and replay evidence, never executable
-- Lean code. Resolve its closed set in isolation with the same strict
-- verifier as pack --proof. Check that resolution preserved the entire set.
private def openWorker (path : String) (proof : Option System.FilePath) : IO Pack.Worker := do
  let some cert := proof | return .loaded (← IO.ofExcept (Json.parse (← readSource path) >>= Pack.load))
  requireProofModules
  let snap ← IO.ofExcept (Original.readOriginal (← readSource cert))
  let policy ← IO.ofExcept (Pack.against snap (← IO.FS.readBinFile path))
  IO.FS.withTempDir fun dir => do
    let root := dir / "0.fox"
    for (src,i) in (snap.source :: snap.libraries).zipIdx do
      IO.FS.writeFile (dir / s!"{i}.fox") src
    let (src,libs,_) ← checkedInputs root.toString (some cert) none
    unless src == snap.source && libs == snap.libraries do
      throw <| IO.userError "the certificate and resolved dependencies do not agree"
  return .rechecked policy

private def planArgs (args : List String) : Option (String × Option System.FilePath) := do
  let (path,cert) ← match args with
    | [path] => some (path,none)
    | ["--proof",cert,path] => some (path,some cert)
    | _ => none
  guard (!(path :: cert.toList).any (fun s => s == "-" || s.startsWith "--"))
  return (path,cert.map System.FilePath.mk)

private def description (worker : Pack.Worker) : IO CLI.Result := do
  let data ← IO.ofExcept (Interface.describe worker.policy)
  let data := data.setObjVal! "sourceCertified" (toJson worker.sourceCertified)
  return {text := data.compress, status := "described", details := data.setObjVal! "certified" (toJson false)}

private def decisions (file request : String) (batch explain json : Bool) : IO UInt32 := do
  let print := printResult "decide" file (json || batch)
  let prepared ← attempt file fun sink => do
    let (src,files,_) ← checkedInputs file none sink
    IO.ofExcept (Portable.prepare src files)
  match prepared with
  | .error problem => print problem
  | .ok policy =>
    let evaluate := fun (src : IO String) => capture request fun sink => do
      let data ← Diagnostic.withSource request "" (sink := sink) do
        IO.ofExcept (Json.parse (← src) >>= fun input => policy.decide input explain)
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

private def commands := ["parse","check","prove","generate","verify","extract","migrate","replay","diff","ask","decide","cases","pack","run","describe","recertify"]

private def execute (args : List String) (json : Bool) : IO UInt32 := do
  let mode :: rest := args | return ← badArgs json
  let usageError := badArgs json mode
  if mode == "run" then
    let ready := rest.head? == some "--ready"
    let some (path,proof) := planArgs (if ready then rest.tail else rest) | return ← usageError
    if json then return ← usageError
    try return ← (← openWorker path proof).serve ready
    catch err =>
      IO.eprintln err
      return 2
  let output := emit mode
  if mode == "describe" then
    if let ["--source",file] := rest then
      if file.startsWith "--" then return ← usageError
      return ← output file json fun sink => do
        let (src,libs,_) ← checkedInputs file none sink
        description (.loaded (← IO.ofExcept (Portable.prepare src libs)))
    let some (path,proof) := planArgs rest | return ← usageError
    return ← output path json fun _ => do description (← openWorker path proof)
  if mode == "migrate" then
    let reference := fun (args : List String) => match args with
      | "--against" :: src :: more => (some src,more)
      | _ => (none,args)
    let read := fun (name : String) => do IO.ofExcept (Json.parse (← inputText name))
    if let "--verify-review" :: path :: args := rest then
      let (source,files) := reference args
      let [cert,oldPlan,newPlan] := files | return ← usageError
      if (path :: files ++ source.toList).any (·.startsWith "--") || rest.count "-" > 1 then return ← usageError
      return ← output path json fun _ => do
        IO.ofExcept (ReviewCertificate.verify (← read oldPlan) (← read newPlan)
          (← read path) (← read cert) (← source.mapM read))
    if let "--review" :: path :: args := rest then
      let (source,args) := reference args
      let cert := args.head? == some "--certificate"
      if cert && !json then return ← usageError
      let (rights,mapping,files) := match args with
        | "--certificate" :: more => (none,none,more)
        | "--entitlements" :: file :: more => (some file,none,more)
        | "--map" :: file :: more => (none,some file,more)
        | _ => (none,none,args)
      let [oldFile,newFile] := files | return ← usageError
      if (path :: files ++ source.toList ++ rights.toList ++ mapping.toList).any (·.startsWith "--") ||
          rest.count "-" > 1 then return ← usageError
      return ← output path json fun sink => do
        let checked := fun file => do
          let data ← comparisonInput file sink
          if let .inl r := data then
            requireCoverage sink (processInfo r) file r.coverageIssues false
          pure data
        let raw ← read path
        if let some file := source then
          if let .error why := LiveReview.checkSource (← read file) raw then
            let stop := LiveReview.held why
            return {stop with details := stop.details.mergeObj (Json.mkObj
              [("sourceCompared",toJson false),("installed",toJson false)])}
        let a ← checked oldFile
        let b ← checked newFile
        let r ← if let some file := mapping then LiveLayout.run a b raw (← inputText file)
          else LiveReview.run a b raw (← rights.mapM inputText)
        let r := {r with details := r.details.setObjVal! "sourceCompared" (toJson source.isSome)}
        if cert then IO.ofExcept (ReviewCertificate.issue a b raw r source.isSome) else pure r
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
        let input ← Original.original file
        let inputs ← IO.ofExcept (Original.originalFiles input)
        if let some dir := out then
          Original.publish dir fun tmp => do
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
      let text ← Application.extractFile (← readSource file) against
      return {text, details := Json.mkObj [("source",toJson text)]}
  if mode == "replay" && rest.head? == some "--history" then
    let [_,file,path] := rest | return ← usageError
    if file.startsWith "--" || path.startsWith "--" || (file == "-" && path == "-") then
      return ← usageError
    return ← output path json fun sink => do
      let .inl r ← comparisonInput file sink |
        throw <| IO.userError "--history supports one ordinary process"
      requireCoverage sink (processInfo r) file r.coverageIssues false
      let p ← IO.ofExcept (prepareDecision r)
      return CLI.History.run p (← inputText path)
  if mode == "ask" then
    let auto := rest.head? == some "--auto"
    let args := if auto then rest.drop 1 else rest
    let (path,files) := match args with
      | "--input" :: path :: files => (path,files)
      | files => ("",files)
    if path.isEmpty && (!auto || args.head? == some "--input") then return ← usageError
    if files.length < 2 || files.eraseDups.length != files.length || path.startsWith "--" ||
        files.any (fun f => f == "-" || f.startsWith "--") then return ← usageError
    let label := if path.isEmpty then "<generated>" else path
    return ← output label json fun sink => do
      if files.length > 8 then throw <| IO.userError "inconclusive: ask supports at most 8 candidates"
      let candidates ← files.mapM fun file => do
        match ← comparisonInput file sink with
        | .inr (_,_,p) => return Ask.Candidate.mk file (.flow p) none
        | .inl r =>
          requireCoverage sink (processInfo r) file r.coverageIssues false
          let p ← IO.ofExcept (Portable.prepare r.snapshot.source r.snapshot.libraries)
          return Ask.Candidate.mk file p (some r)
      let panel ← if path.isEmpty then pure "" else inputText path
      Diagnostic.withSource label panel (sink := sink) do
        Ask.run candidates.toArray panel auto
  if mode == "diff" then
    let exact := rest.head? == some "--exact"
    let rest := if exact then rest.drop 1 else rest
    let [oldFile,newFile] := rest | return ← usageError
    if rest.any (·.startsWith "--") || rest.count "-" > 1 then return ← usageError
    return ← output newFile json fun sink => do
      let a ← comparisonInput oldFile sink
      let b ← comparisonInput newFile sink
      if exact then
        match a,b with
        | .inr (_,_,left),.inr (_,_,right) =>
          return Diff.Exact.report oldFile (Diff.Exact.compare (.flow left) (.flow right))
        | .inl left,.inl right =>
          requireCoverage sink (processInfo left) oldFile left.coverageIssues false
          requireCoverage sink (processInfo right) newFile right.coverageIssues false
          return Diff.Exact.report oldFile (Diff.exactProcesses left right)
            (Recorded.journaled left.program && Recorded.journaled right.program)
        | _,_ => return Diff.Exact.report oldFile (.error "A process and a flow have different input protocols.")
      if let (.inr (src,deps,left),.inr (other,files,right)) := (a,b) then
        return ← IO.ofExcept (Diff.Execution.flows oldFile left right (src == other && deps == files))
      let (.inl before,.inl after) := (a,b)
        | throw <| IO.userError "inconclusive: a process and a flow have different input protocols"
      let changes ← Diff.compareReports before after
      let changed := !changes.isEmpty
      let decisions := if changes.any (·.kind == "schema") then "not_compared"
        else if changes.any (·.kind == "decision") then "different" else "same"
      let summary := if changes.any (·.kind == "journal_trace") && decisions == "same" then
          ["The ordinary handlers agree. The journal protocol distinguishes these editions."]
        else if changed && decisions == "same" then
          ["The two handlers give the same answers on all shared typed routes."] else []
      let text := if changed then String.intercalate "\n" (changes.toList.map (·.text) ++ summary)
        else "No changes in typed decisions, timers, undo eligibility or declared requirements."
      return {text, code := if changed then 1 else 0
              status := if changed then "changed" else "unchanged"
              details := Json.mkObj [("beforeFile",toJson oldFile),("changes",.arr (changes.map (·.details))),
                ("scope",toJson "typed steps"),("sharedRouteDecisions",toJson decisions),("certified",toJson false)]}
  if mode == "recertify" then
    let ["--out",dest,file,cert] := rest | return ← usageError
    if [dest,file,cert].any (fun s => s.isEmpty || s.startsWith "--") then return ← usageError
    return ← output file json fun sink => do
      let (_,_,name) ← checkedInputs file (some cert) sink (some dest)
      return {text := s!"recertified  {name}  (new proof in {dest}, old proof text unchecked)",
              status := "proved", details := Json.mkObj [("certified",toJson true),
                ("oldProofVerified",toJson false),("directory",toJson dest)]}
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
      let (src,files,name) ← checkedInputs file proof sink
      let data := Pack.encode src files
      discard <| IO.ofExcept (Pack.load data)
      if let some plan := against then
        unless (← IO.FS.readBinFile plan) == Pack.bytes ⟨src,files⟩ do
          throw <| IO.userError s!"saved plan {plan} differs from the checked source"
        let details := Json.mkObj [("artifact",toJson plan), ("sourceCertified",toJson proof.isSome),
          ("certified",toJson false), ("comparison",toJson "bytes")]
        return {text := s!"matched  {plan}  ({name})", status := "matched", details}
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
  if mode == "check" && rest.contains "--against" then
    let ["--against",approved,file] := rest | return ← usageError
    if [approved,file].any (·.startsWith "--") || rest.count "-" > 1 then return ← usageError
    return ← output file json fun sink => do
      let (src,libs,_) ← checkedInputs approved none sink
      let (next,files,_) ← checkedInputs file none sink
      let change ← IO.ofExcept (Baseline.difference ⟨src,libs⟩ ⟨next,files⟩)
      let details := Json.mkObj [("approvedFile",toJson approved),("strict",toJson true),
        ("obligationsUnchanged",toJson change.isNone),("certified",toJson false)]
      if let some reason := change then
        return {
          text := "Review the changed obligation. " ++ reason
          code := 1
          status := "changed"
          details := details.setObjVal! "reason" (toJson reason)}
      return {text := "Both editions passed strict checks. Protected obligations are unchanged.",details}
  if mode == "verify" then
    let [file,cert] := rest | return ← usageError
    if rest.any (·.startsWith "--") then return ← usageError
    return ← output file json fun sink => do
      let source ← readSource file
      Diagnostic.withSource file source (runFile mode file source none false strict partialOK sink (some cert)) sink
  if mode == "generate" && rest.contains "--target" then
    return ← output "" json fun _ => throw <| IO.userError "standalone targets retired, use vowfox pack and vowfox run"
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
          Diagnostic.withSource file source (runFile mode file source dest verbose strict partialOK sink) sink
        match out with
        | none => run none
        | some dest =>
          let dest := if scan then dest / toString (hash file) else dest
          Artifacts.update dest file (mode == "generate") (fun tmp => run (some tmp))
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
