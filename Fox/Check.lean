import Fox.Source
import Fox.Plan
import Fox.Review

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

def Report.reviewSummary (r : Report) := Review.summary r.program r.gaps

def validate (qs : Array Finding) : IO Unit := do
  let failed := qs.filter (!·.matches)
  if !failed.isEmpty then
    throw <| IO.userError (String.intercalate "\n" (failed.toList.map Finding.describe))

def analyzeSnapshot (snapshot : Snapshot) : IO Report := do
  let (unit,_) ← IO.ofExcept snapshot.resolve
  let m ← IO.ofExcept (compile unit)
  let p ← IO.ofExcept (plan m)
  let localChecks ← solve (obligations m ++ p.extra)
  let failures := localChecks.filter (!·.matches)
  unless failures.isEmpty do
    throw <| IO.userError (← Review.failures m unit failures)
  let (paths, checks) ← checkPaths m p.exchanges (Review.historyContext m)
  validate checks
  let (examples,histories) ← IO.ofExcept ((p.traces m).mapError (Review.traceError snapshot m))
  let covers ← IO.ofExcept <| (Review.coverTraces m p.exchanges checks).mapError
    ("inconclusive: could not replay cover evidence, " ++ ·)
  return ⟨snapshot, m, localChecks ++ checks, paths, examples, p.duties, histories, ← Review.gaps m, covers⟩

def analyze (source : String) : IO Report := do
  analyzeSnapshot ⟨source,[]⟩

def kernelCheck (path : System.FilePath) : IO Unit := do
  let res ← try IO.Process.output { (← runtimeTool "lean") with args := #["-DwarningAsError=true", path.toString]}
    catch e => throw <| IO.userError s!"inconclusive: could not invoke Lean on {path}\n{e}"
  if res.exitCode != 0 then
    throw <| IO.userError s!"Lean did not certify {path}\n{(res.stdout ++ res.stderr).take 1500}"

def Report.write (r : Report) (dir : System.FilePath) (prove : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let baseName := r.program.name.replace "." "_"
  let review := dir / (baseName ++ ".review.md")
  -- Invalidate an earlier positive report before replacing its evidence.
  if ← review.pathExists then IO.FS.removeFile review
  IO.FS.writeFile (dir / (baseName ++ ".smt2")) (script (r.findings.map Finding.query))
  if prove then
    let path := dir / (baseName ++ ".lean")
    IO.FS.writeFile path (Proof.generate r.snapshot r.program r.findings)
    kernelCheck path
  let text ← Review.render r.snapshot r.program r.gaps prove r.examples r.histories r.paths r.findings.size r.covers
  IO.FS.writeFile review text

end Fox
