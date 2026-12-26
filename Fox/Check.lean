import Fox.Check.Reachability
import Fox.Certificate.Source
import Fox.Check.Plan
import Fox.Check.Diagnostic

namespace Fox

structure Report where
  snapshot : Snapshot
  program : Program
  findings : Array Finding
  paths : Nat
  examples : Nat
  duties : List Duty
  histories : Nat
  gaps : List Review.Gap
  covers : Table String
  reachability : Reachability.Review
  probes : Array Finding

def Report.reviewSummary (r : Report) := Review.summary r.program r.gaps

-- Coverage and reachability are separate from the truth of the declared
-- obligations. Never turn a proof of just those obligations into a green gate.
def Report.coverageIssues (r : Report) : List String := Id.run do
  let mut issues := r.reachability.warnings
  if let some g := r.gaps.head? then
    let n := (r.gaps.map (·.route.title)).eraseDups.length
    issues := s!"incomplete step contracts on {Diagnostic.quantity n "route"}, including {g.route.title}" :: issues
  return issues

def Report.result (r : Report) (file : String) (prove verbose : Bool) : String := Id.run do
  let count := r.program.routes.length
  let covered := count - (r.gaps.map (·.route.title)).eraseDups.length
  let samples := if r.examples == 0 then "" else s!", {Diagnostic.quantity r.examples "example"} passed"
  let status := if !r.coverageIssues.isEmpty then
      if prove then "partial proof" else "partial"
    else if prove then "proved" else "ok"
  let mut lines := #[s!"{status}  {file}  ({covered}/{count} routes fully covered{samples})"]
  if !r.program.annotations.any (·.kind == "contract") then
    lines := lines.push "warning: no contracts were written"
  else if !r.program.annotations.any (fun n => n.kind == "contract" && n.has "premise") then
    lines := lines.push "warning: no step contracts were written"
  else if !r.gaps.isEmpty then
    let partials := r.gaps.countP (·.kind == "partial")
    let missing := r.gaps.countP (·.kind == "missing")
    if partials > 0 then
      lines := lines.push s!"warning: contracts leave some decisions open on {Diagnostic.quantity partials "route"}"
    if missing > 0 then
      lines := lines.push s!"warning: some inputs have no contract on {Diagnostic.quantity missing "route"}"
  for warning in r.reachability.warnings do lines := lines.push ("warning: " ++ warning)
  for c in r.program.annotations.filter (·.kind == "progress") do
    let assumptions := (c.all "assumption").map fun a =>
      if a.text == "timers" then "timer delivery" else a.text
    unless assumptions.isEmpty do
      lines := lines.push s!"  {c.word 1} assumes {String.intercalate " and " assumptions}"
  if verbose then
    unless r.reachability.terminals.isEmpty do
      lines := lines.push ("  Reachable states without outgoing commits: " ++ String.intercalate ", " r.reachability.terminals)
    let sat := (r.findings.filter (·.sat)).size
    lines := lines.push s!"  Lean and Z3: {r.findings.size} formulas ({sat} witnesses, {r.findings.size - sat} exclusions)"
    lines := lines.push s!"  History: {r.paths} symbolic prefixes, {r.duties.length} commitments, {r.histories} journal histories"
    if prove then lines := lines.push "  Lean checked the generated certificate."
  return String.intercalate "\n" lines.toList

def validate (qs : Array Finding) : IO Unit := do
  let failed := qs.filter (!·.matches)
  if !failed.isEmpty then
    throw <| IO.userError (String.intercalate "\n" (failed.toList.map Finding.describe))

private def analyzeWith (snapshot : Snapshot) (file : String) (saved : Option Ask) (sink : Diagnostic.Sink) : IO Report := do
  let (unit,_) ← IO.ofExcept snapshot.resolve
  let m ← IO.ofExcept (compile unit)
  let p ← IO.ofExcept (plan m)
  let localChecks ← (saved.getD solve) (obligations m ++ p.extra)
  let failures := localChecks.filter (!·.matches)
  unless failures.isEmpty do
    if saved.isSome then throw <| IO.userError s!"saved evidence disagrees with {failures[0]!.query.label}"
    let display := Diagnostic.display m (← IO.ofExcept snapshot.surface)
    if file.isEmpty then
      let errors ← Review.failures m failures (Review.diagnose m unit)
      throw <| IO.userError (String.intercalate "\n\n" errors.toList)
    let issue := Diagnostic.finding display (Diagnostic.source file snapshot.source) m unit p
    Diagnostic.raiseMany sink (← Review.failures m failures issue)
  let (paths, checks) ← try checkPaths m p.exchanges (Review.historyContext m) (saved.getD solveHistory)
    catch e =>
      if file.isEmpty then throw e
      Diagnostic.fail sink (Diagnostic.historyError (Diagnostic.source file snapshot.source) m e.toString)
  validate checks
  let (examples,histories) ← match p.traces m with
    | .ok pair => pure pair
    | .error msg =>
      if file.isEmpty then throw <| IO.userError (Review.traceError snapshot m msg)
      else Diagnostic.fail sink (Diagnostic.traceError (Diagnostic.source file snapshot.source) m msg)
  let covers ← IO.ofExcept <| (Review.coverTraces m p.exchanges checks).mapError
    ("inconclusive: could not replay cover evidence, " ++ ·)
  let probes ← IO.mkRef #[]
  let ask : Ask := fun qs => do
    let fs ← (saved.getD solveHistory) qs
    probes.modify (· ++ fs)
    return fs
  let gaps ← Review.gaps m ask
  let reachability ← Reachability.inspect m (ask := ask)
  return ⟨snapshot, m, localChecks ++ checks, paths, examples, p.duties, histories, gaps, covers, reachability, ← probes.get⟩

def analyzeSnapshot (snapshot : Snapshot) (file := "") (certificate : Option System.FilePath := none)
    (sink : Diagnostic.Sink := none) : IO Report :=
  match certificate with
  | none => analyzeWith snapshot file none sink
  | some path => Proof.replay path fun ask => analyzeWith snapshot file (some ask) sink

def Report.certificate (r : Report) (app : Option (String × String) := none) :=
  Proof.generate r.snapshot r.program r.findings app r.probes

def analyze (source : String) : IO Report := do
  analyzeSnapshot ⟨source,[]⟩

def kernelCheck (path : System.FilePath) : IO Unit := do
  let missing := fun detail => IO.userError
    s!"inconclusive: could not invoke Lean on {path}\n  Install {proofToolchain} with Elan or use vow-linux-x86_64-full.\n{detail}"
  -- Elaborating the embedded syntax tree for the nine fulfillment
  -- histories overflows Lean's default worker stack. Size it in KiB.
  let opts := #["-s65536", "-DwarningAsError=true", path.toString]
  let res ← try IO.Process.output { (← runtimeTool "lean") with args := opts}
    catch e => throw (missing e.toString)
  if res.exitCode != 0 then
    let detail := ((res.stdout ++ res.stderr).take 1500).toString
    if res.exitCode == 127 || detail.contains "could not execute external process 'lean'" then
      throw (missing detail)
    throw <| IO.userError s!"Lean did not certify {path}\n{detail}"

def Report.writeProof (r : Report) (dir : System.FilePath) : IO String := do
  let name := r.program.name.replace "." "_" ++ ".lean"
  let cert := r.certificate
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / name) cert
    kernelCheck (tmp / name)
  IO.FS.writeFile (dir / name) cert
  return name

def Report.write (r : Report) (dir : System.FilePath) (prove : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let baseName := r.program.name.replace "." "_"
  let review := dir / (baseName ++ ".review.md")
  let path := dir / (baseName ++ ".lean")
  let smt := dir / (baseName ++ ".smt2")
  for old in [review,path,smt] do
    if ← old.pathExists then IO.FS.removeFile old
  let text ← Review.render r.snapshot r.program r.gaps prove r.examples r.histories r.paths r.findings.size r.covers
  if prove then discard <| r.writeProof dir
  IO.FS.writeFile smt (script (r.findings.map Finding.query))
  let notes := r.reachability.warnings ++ (if r.reachability.terminals.isEmpty then [] else
    ["Reachable states without outgoing commits: " ++ String.intercalate ", " r.reachability.terminals])
  let appendix := if notes.isEmpty then "" else
    "\n## Reachability diagnostics\n\n" ++ String.intercalate "\n" (notes.map ("- " ++ ·)) ++ "\n"
  IO.FS.writeFile review (text ++ appendix)

end Fox
