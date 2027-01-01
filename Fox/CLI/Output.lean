import Fox.Flow.Evidence
import Fox.Recorded

namespace Fox.CLI
open Lean (toJson Json)

structure Result where
  text : String
  details : Json := Json.mkObj []
  code : UInt32 := 0
  status : String := "ok"
  errors : Array Json := #[]
  stderr : String := ""

def Result.json (r : Result) (file : String) : Json :=
  r.details.mergeObj (Json.mkObj [("file",toJson file),("status",toJson r.status),
    ("exitCode",toJson r.code.toNat),("diagnostics",.arr r.errors)])

def Result.command (r : Result) (mode file : String) : Json :=
  (r.json file).setObjVal! "command" (toJson mode)

def attempt (file : String) (run : Diagnostic.Sink → IO α) : IO (Except Result α) := do
  let sink ← IO.mkRef #[]
  try return .ok (← run (some sink))
  catch e =>
    let fallback := Diagnostic.problem (Diagnostic.source file "") e.toString
    let errors ← sink.get
    let stderr := if Diagnostic.formatted e.toString then e.toString else fallback.text
    let pending := stderr.startsWith "inconclusive["
    return .error {
      text := "", stderr, code := if pending then 3 else 1
      status := if pending then "inconclusive" else "failed"
      errors := if errors.isEmpty then #[fallback.data] else errors}

def capture (file : String) (run : Diagnostic.Sink → IO Result) : IO Result := do
  match ← attempt file run with
  | .error problem => return problem
  | .ok result => return result

def status (issues : List String) (certified : Bool) :=
  if !issues.isEmpty then "partial" else if certified then "proved" else "ok"

def processInfo (r : Report) : Json :=
  let m := r.program
  let holes := r.gaps.map fun gap => Json.mkObj [
    ("kind",toJson gap.kind),("input",Diagnostic.inputJson m gap.route gap.env)]
  let assumptions := (m.annotations.filter (·.kind == "progress")).map fun n =>
    Json.mkObj [("claim",toJson (n.word 1)),("assumes",toJson ((n.all "assumption").map Node.text))]
  let total := m.routes.length
  let covered := total - (r.gaps.map (·.route.title)).eraseDups.length
  Json.mkObj [("kind",toJson "process"),("module",toJson m.name),
    ("coverage",Json.mkObj [("total",toJson total),("covered",toJson covered),("gaps",toJson holes)]),
    ("warnings",toJson r.coverageIssues),("assumptions",toJson assumptions),
    ("examples",toJson r.examples),("histories",toJson r.histories),("formulas",toJson r.findings.size),
    ("paths",toJson r.paths),("timers",toJson (m.timers.map fun (s,d) => Json.mkObj [
      ("state",toJson s),("origin",toJson "stage entry"),("lastOnTimeMs",toJson d),
      ("firstExpiredMs",toJson (d+1))])),("timersMs",Json.mkObj (m.timers.map fun (s,t) => (s,toJson t)))]

def flowInfo (v : Flow.Verification) (issues : List String) : Json :=
  let populations := (Flow.sizes v.checks).map fun k =>
    Json.mkObj [("cases",toJson k),("assertions",toJson (v.checks.countP (·.1 == k)))]
  let graphs := v.graphs.map fun g =>
    Json.mkObj [("cases",toJson g.size),("configurations",toJson g.nodes.size)]
  let inherited := v.inheritedChecks
  let inner := v.openInputs.map fun (name,path,inlets) =>
    Json.mkObj [("alias",toJson name),("module",toJson path),("inlets",toJson inlets),
      ("carriedChecks",toJson ((inherited.lookup name).getD []))]
  let left := v.leftOut.map fun (path,checks) =>
    Json.mkObj [("module",toJson path),("checks",toJson checks)]
  Json.mkObj [("kind",toJson "flow"),("module",toJson v.name),("populations",toJson populations),
    ("graphs",toJson graphs),("warnings",toJson issues),("fairness",toJson false),
    ("successfulBatchesOnly",toJson true),("inlets",toJson v.inlets),
    ("innerFlows",toJson inner),("notCarriedOver",toJson left),
    ("participants",toJson (v.participants.map fun (_,r) => processInfo r))]

def replayResult (r : Recorded.Comparison) : Result :=
  let s := r.summary
  let reasons := s.reasons.map fun (message,w) =>
    Json.mkObj [("message",toJson message),("count",toJson w.weight),("trace",toJson w.steps),
      ("logLine",toJson w.logLine),("event",toJson w.event)]
  let coverage := match r.coverage with
    | none => []
    | some c => [("branchCoverage",toJson c)]
  let extras := match r.repro with
    | none => coverage
    | some b => ("repro",toJson b) :: coverage
  let missing := if r.checksWork then s.unobserved else 0
  let status := if r.exitCode == 3 then "inconclusive" else if r.exitCode != 0 then "failed"
    else if missing > 0 || s.skipped > 0 then "partial" else "ok"
  let stderr := if r.exitCode == 3 then "inconclusive[input]: no cases compared" else r.error?.getD ""
  let errors := if r.exitCode == 0 then #[] else #[Json.mkObj [
    ("code",toJson "replay"),("message",toJson (r.error?.getD "recorded decisions disagree")),
    ("reasons",toJson reasons)]]
  {text := String.intercalate "\n" r.lines, status, code := r.exitCode, errors, stderr
   details := Json.mkObj (extras ++ [("matched",toJson s.matched),("disagreed",toJson s.deviations),
     ("excluded",toJson s.skipped),("duplicates",toJson s.retries),("missingRequests",toJson missing),
     ("reasons",toJson reasons),("exported",toJson (r.exported.map (·.2.2)))])}

-- Parse every .fox file in the project. Broken documents are entries too,
-- so a typo cannot quietly remove a process from CI.
partial def discover (dir : System.FilePath) : IO (List String) := do
  let mut files := []
  for e in ← dir.readDir do
    let kind := (← e.path.symlinkMetadata).type
    if kind == .dir && !e.fileName.startsWith "." &&
        !["target","node_modules"].contains e.fileName then
      files := (← discover e.path) ++ files
    else if kind == .file && e.path.extension == some "fox" then
      -- Report an unreadable file on its own line and keep the rest of the scan.
      let src ← try some <$> readSource e.path catch _ => pure none
      if let some doc := src.bind (Parser.parse · |>.toOption) then
        if ["library","migration"].contains doc.kind then continue
      files := e.path.toString :: files
  return files.mergeSort (· ≤ ·)

end Fox.CLI
