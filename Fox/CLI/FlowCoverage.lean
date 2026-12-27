import Fox.Flow.Evidence
import Fox.Check.Branch

namespace Fox.CLI.FlowCoverage
open Flow
open Lean (Json toJson)

private abbrev Hits := Std.HashSet (String × Branch.Key)

structure Counts where
  committed : Nat := 0
  capacity : Nat := 0
  refused : Nat := 0
  finished : Nat := 0
  accepted : Hits := {}
  rejections : Hits := {}
  rolledBack : Hits := {}

def Counts.merge (a b : Counts) : Counts where
  committed := a.committed + b.committed
  capacity := a.capacity + b.capacity
  refused := a.refused + b.refused
  finished := a.finished + b.finished
  accepted := a.accepted.union b.accepted
  rejections := a.rejections.union b.rejections
  rolledBack := a.rolledBack.union b.rolledBack

inductive Outcome where
  | committed
  | capacity (limits : List String)
  | refused (reason : String)
  | finished

def Outcome.describe : Outcome → String
  | .committed => "commit"
  | .capacity limits => "blocked by capacity " ++ String.intercalate ", " limits
  | .refused reason => "blocked by refusal " ++ reason
  | .finished => "blocked, participant finished"

-- Trace only for coverage and diagnostics. Check the proposal against
-- the decision already made by the host, including the final capacity test.
def inspect (m : Flow.Model) (p : Population) (i : Nat) (c : Case) (e : Delivery)
    (actual : Option Batch) : Check (Outcome × Array TurnLog) := do
  let sampled := if Zone.dense m then strip c else c
  let (proposal,trace) ← cascadeWithTrace m sampled e (fun _ => turnAt m sampled e) true
  match proposal,actual with
  | none, none =>
    if closedPort m c (e.1,e.2.tag) then return (.finished,trace)
    let some ({answer := .reject reason, ..} : TurnLog) := trace.back?
      | throw "inconclusive: missing refusal in traced cascade"
    return (.refused reason,trace)
  | some b, none =>
    let next := p.set! i (Zone.Cutoff.result m c b)
    let limits := m.capacities.filterMap fun cap =>
      if allowed {m with capacities := [cap]} next then none else some cap.1
    if limits.isEmpty then throw "inconclusive: blocked batch disagrees with traced capacity"
    return (.capacity limits,trace)
  | some b, some done =>
    unless done == {b with population := p.set! i (Zone.Cutoff.result m c b)} do
      throw "inconclusive: traced cascade disagrees with committed batch"
    return (.committed,trace)
  | none, some _ => throw "inconclusive: traced cascade refused a committed batch"

def record (m : Flow.Model) (outcome : Outcome) (trace : Array TurnLog) (totals : Counts) : Check Counts := do
  let mut totals := match outcome with
    | .finished => {totals with finished := totals.finished + 1}
    | .refused _ => {totals with refused := totals.refused + 1}
    | .capacity _ => {totals with capacity := totals.capacity + 1}
    | .committed => {totals with committed := totals.committed + 1}
  for turn in trace do
    let r := (m.roles.lookup turn.participant).get!
    if turn.event.tag == "undo" || r.journal.any (fun j => (j.roles.lookup turn.event.tag).isSome) then
      continue
    let answer : Answer := match turn.answer with
      | .reject reason => .reject reason
      | .commit slot ws => .commit slot.state ws
    let key := (turn.participant,← Branch.hit r.program turn.prior turn.event answer)
    match turn.answer with
    | .reject _ => totals := {totals with rejections := totals.rejections.insert key}
    | .commit .. =>
      if let .committed := outcome then totals := {totals with accepted := totals.accepted.insert key}
      else totals := {totals with rolledBack := totals.rolledBack.insert key}
  return totals

private def select (name : String) (hits : Hits) : Branch.Hits :=
  hits.fold (fun out (a,k) => if a == name then out.insert k else out) {}

def report (v : Verification) (totals : Counts) : Check (String × Json) := do
  let mut participants := []
  let mut lines := [s!"matching scenarios: {totals.committed} committed, {totals.capacity} blocked by capacity, {totals.refused} refused, {totals.finished} already finished"]
  let mut covered := 0
  let mut total := 0
  for (name,r) in v.model.roles do
    let some source := v.participants.lookup r.program.name | throw "missing participant snapshot"
    let root ← source.snapshot.surface
    let view := Branch.coverage r.program root
    let commits := select name totals.accepted
    let refusals := select name totals.rejections
    let observed := view (commits.union refusals)
    let locations := fun (hits : Branch.Hits) =>
      let c := view hits
      toJson (c.covered ++ c.defaults)
    let detail := Json.mkObj [("module",toJson r.program.name),("commits",locations commits),
      ("refusals",locations refusals),("rolledBack",locations (select name totals.rolledBack))]
    participants := (name,(toJson observed).mergeObj detail) :: participants
    covered := covered + observed.covered.size
    total := total + observed.total
    lines := lines ++ [s!"  {name} ({r.program.name}): {observed.covered.size}/{observed.total} explicit branches, {Diagnostic.quantity observed.defaults.size "default route"}"]
    lines := lines ++ observed.missed.toList.map fun b =>
      s!"    missed line {b.line}: {b.state} / {b.event}, branch {b.index} ({b.kind})"
  let blocked := Json.mkObj [("capacity",toJson totals.capacity),("refusal",toJson totals.refused),
    ("finished",toJson totals.finished)]
  return (String.intercalate "\n" lines,Json.mkObj [("covered",toJson covered),("total",toJson total),
    ("committedBatches",toJson totals.committed),("blocked",blocked),
    ("participants",Json.mkObj participants.reverse)])

end Fox.CLI.FlowCoverage
