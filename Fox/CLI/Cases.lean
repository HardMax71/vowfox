import Fox.CLI.Decision
import Fox.Codegen.Scenarios

/- A step holds a request for vowfox decide and the reply it gives. The replies come from
   the run behind the generated tests, so the two can be compared. -/
namespace Fox.CLI.Cases
open Lean (Json toJson)
open Codegen (Probe Scenario Turn)
open Recorded (Keys)

private def request (policy : DecisionPolicy) (keys : Keys) (frame : Frame Record) (age : Nat)
    (input : Runtime.Input Record) : Check Json := do
  let ⟨m,_,types,machine⟩ := policy
  let stored := recordOf m types keys m.states "state"
  let event ← match input with
    | .wake => pure (toJson "wake")
    | .undo => pure (toJson "undo")
    | .event e => recordOf m types keys m.events "port" e
  let stack ← if machine.canUndo then pure [("stack",toJson (← frame.stack.mapM stored))] else pure []
  return (← stored frame.current).mergeObj (Json.mkObj ([("ageMs",toJson age),("event",event)] ++ stack))

private def step (now : Nat) (request expect : Json) : Json :=
  Json.mkObj [("nowMs",toJson now),("request",request),("expect",expect)]

private def reply (policy : DecisionPolicy) (keys : Keys) (t : Turn) : Check Json :=
  replyJson policy keys t.answers t.saved.frame (t.now - t.saved.entered)

private def steps (policy : DecisionPolicy) (s : Scenario) : Check (Array Json) := do
  let mut store : Runtime.Store Record Record := {frame := ⟨s.initial,[]⟩}
  let mut rows := #[]
  for t in s.turns do
    let asked ← request policy s.keys store.frame (t.now - store.entered) t.input
    rows := rows.push (step t.now asked (← reply policy s.keys t))
    store := t.saved
  return rows

/-- JSON has no value outside a choice or a boolean, so those inputs can't be written down. -/
private def writable (policy : DecisionPolicy) (schema : Schema) (r : Record) : Bool :=
  let fields := (schema.lookup r.tag).getD []
  r.fields.all fun (name,e) =>
    let ty := (fields.lookup name).getD ""
    let choices := if ty == Boolean.storage then some 2
      else ((policy.types.lookup ty).filter (·.has "|")).map (·.names.length)
    choices.all fun n => 0 ≤ e.val [] && e.val [] < n

private def probed (policy : DecisionPolicy) (keys : Keys) (p : Probe) : Check Json := do
  let asked ← request policy keys ⟨p.state,[]⟩ 0 (.event p.event)
  let expect ← match p.result with
    | .ok t => reply policy keys t
    | .error _ => pure (Json.mkObj [("decision",toJson "invalid")])
  return step 0 asked expect

def «export» (r : Report) : Check Json := do
  let policy ← prepareDecision r
  let m := policy.program
  let mut rows := #[]
  for s in ← Codegen.scenarios m r.findings do
    rows := rows.push (Json.mkObj [("name",toJson s.name),("steps",.arr (← steps policy s))])
    let probes := s.probes.filter fun p =>
      writable policy m.states p.state && writable policy m.events p.event
    for (p,i) in probes.zipIdx do
      let name := s!"{s.name} {i+1}"
      rows := rows.push (Json.mkObj [("name",toJson name),("steps",.arr #[← probed policy s.keys p])])
  return Json.mkObj [("version",toJson 1),("process",toJson m.name),("cases",.arr rows)]

end Fox.CLI.Cases
