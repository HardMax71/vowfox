import Fox.CLI.Diff

namespace Fox.CLI.Ask
open Lean (toJson Json)

structure Candidate where
  file : String
  policy : Portable.Policy
  report : Option Report := none

structure Probe where
  request : Json
  method : String
  steps : Array Json

private def probe (c : Diff.Change) : Option Probe := do
  let req ← ((c.details.getObjValD "probe").getObjVal? "request").toOption
  let method := match c.kind with
    | "execution_trace" => "execution from fresh"
    | "journal_trace" => "committed journal history"
    | k => "hypothetical " ++ k
  let steps := ((c.details.getObjValD "steps").getArr?.toOption.getD #[]).map fun step =>
    Json.mkObj (["case","afterMs","event"].filterMap fun k => (step.getObjVal? k).toOption.map (k,·))
  return ⟨req,method,steps⟩

private def trace (a b : Candidate) (sizes : List Nat) : List Probe := Id.run do
  let .ok c := Diff.Execution.compare a.policy b.policy sizes | return []
  return (probe c).toList

-- Discovery only proposes questions. A second pass runs each request on
-- every candidate and requires a real split on the nominating pair.
def discover (a b : Candidate) : IO (List Probe) := do
  match a.policy,b.policy with
  | .ordinary x,.ordinary y =>
    if Diff.Exact.sameMachine x.program y.program then return []
    let (some l,some r) := (a.report,b.report) | return []
    unless (← IO.ofExcept (Diff.shape l)) == (← IO.ofExcept (Diff.shape r)) &&
        l.program.toSchemaSet == r.program.toSchemaSet do return []
    if let .ok (.inr c) := Diff.Exact.compare a.policy b.policy then
      if let some q := probe c then return [q]
    -- Agreement from fresh can still hide a difference on an inherited case.
    let changes ← Diff.compareReports l r
    let probes := changes.toList.filterMap probe
    if probes.isEmpty then return trace a b [0]
    return probes
  | .journal x j _,.journal y k _ =>
    if Fox.Equivalence.Journals.check x.program y.program j k then return []
    let (some l,some r) := (a.report,b.report) | return []
    unless (← IO.ofExcept (Diff.shape l)) == (← IO.ofExcept (Diff.shape r)) &&
        x.program.toSchemaSet == y.program.toSchemaSet do return []
    return ((Diff.Receipts.compare a.policy b.policy).bind probe).toList
  | .flow l,.flow r =>
    unless (Diff.Execution.compatible l r).isOk do return []
    match Diff.Exact.compare a.policy b.policy with
    | .ok (.inl _) => return []
    | .ok (.inr c) => if let some q := probe c then return [q]
    | .error _ => pure ()
    let sizes := (l.sizes.filter fun n =>
      0 < n && n ≤ Diff.Execution.caseLimit && r.sizes.contains n).eraseDups
    return trace a b sizes
  | _,_ => return []

end Fox.CLI.Ask
