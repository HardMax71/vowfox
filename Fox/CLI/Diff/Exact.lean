import Fox.CLI.Diff.Search
import Fox.Equivalence.Alphabet
import Fox.Equivalence.Explore

/- Exact agreement on the typed public interface from fresh. The output
   distinguishes a checked finite closure from a source proof certificate. -/
namespace Fox.CLI.Diff.Exact
open Lean (toJson Json)
open Fox.Equivalence

private def count (ds : Table Domain) : Check Nat := do
  let mut total := 1
  for (name,d) in ds do
    let .number lo hi := d |
      throw s!"Open key or instant field {name} has no finite enumeration."
    unless lo ≤ hi do throw s!"Empty domain for {name}."
    total := total * (hi+1-lo)
    if total > payloadLimit then throw s!"A port exceeds {payloadLimit} payloads."
  return total

private def checkAlphabet (schemas : List (Table Domain)) : Check Unit := do
  let mut total := 0
  for ds in schemas do
    total := total + (← count ds)
    if total > payloadLimit then throw s!"Exceeded {payloadLimit} input payloads."

private def summary (size states edges : Nat) :=
  Json.mkObj ([("states",toJson states),("transitions",toJson edges)] ++
    if size == 0 then [] else [("cases",toJson size)])

private def stop (reason : String) : Check Change :=
  throw (reason ++ " No equivalence established. Try diff without --exact for a bounded witness.")

private def witness (p : Execution.Pair) (xs : Option (List Execution.Input))
    (states edges : Nat) : Check Change := do
  let some (last :: prior) := xs.map List.reverse |
    stop "The typed disagreement has no replayable input."
  let stats := (summary p.size states edges).setObjVal! "method" (toJson "finite closure")
  match Execution.evidence p prior.reverse last stats with
  | .ok change => return change
  | .error _ => stop "The typed check stopped without a distinguishing execution on the wire."

def ordinaryWord (d : DecisionPolicy) (path : List (Nat × Ordinary.Event))
    (root := Ordinary.start) (elapsed := 0) :
    Option (List Execution.Input) := do
  let mut saved := root
  let mut prior := elapsed
  let mut inputs := []
  for (age,x) in path do
    let age := max prior age
    let e ← match x with
      | .wake => some (toJson "wake")
      | .undo => some (toJson "undo")
      | .event r => Execution.message d.program d.types "" r
    inputs := Execution.Input.mk 0 (age-prior) e :: inputs
    if let some ((_,entered),t) := Ordinary.call d.machine saved (age,x) then
      prior := age-entered
      saved := t
  return inputs.reverse

def flowEvent (p : Portable.Linked.Policy) (e : Flow.Delivery) : Option Json := do
  let name := e.1 ++ "." ++ e.2.tag
  if e.2.tag == "undo" then return toJson name
  if ["amend","correct","reverse"].contains e.2.tag then
    let fs := e.2.fields.map fun (k,v) => (k,toJson (v.val []))
    return Json.mkObj [("port",toJson name),("fields",Json.mkObj fs)]
  let r ← p.model.roles.lookup e.1
  Execution.message r.program (← p.types.lookup e.1) e.1 e.2

def processGraph (a b : DecisionPolicy) : Check (Graph Ordinary.State (Nat × Ordinary.Event)) := do
  unless a.program.toSchemaSet = b.program.toSchemaSet && a.machine.canUndo == b.machine.canUndo do
    throw "Process schemas or undo interfaces differ."
  let ds := a.program.events.filterMap fun (name,fs) =>
    if name == "after" then none else some (Ordinary.schema a.program fs)
  checkAlphabet ds
  return Ordinary.graph a.machine b.machine (Ordinary.events a.program)

private def process (a b : DecisionPolicy) : Check (Array Json ⊕ Change) := do
  match explore (← processGraph a b) with
  | .unresolved why => throw why
  | .checked states edges _ => return .inl #[summary 0 states.length edges]
  | .mismatch path visited edges =>
    return .inr (← witness ⟨.ordinary a,.ordinary b,0⟩ (ordinaryWord a path) visited edges)

-- Compare scalar labels as tokens. Equal storage ranges alone can hide a
-- change of currency scale or the reordering of an enumeration.
private def literals (ts : Table Node) :=
  ts.map fun (k,n) => (k,n.fold fun kind _ cs => if cs.isEmpty then [kind] else cs.flatten)

def flowInputs (a b : Portable.Linked.Policy) : Check (List Nat × List Flow.Delivery) := do
  Execution.compatible a b
  let sizes := a.sizes.eraseDups.mergeSort
  unless !sizes.isEmpty && sizes == b.sizes.eraseDups.mergeSort &&
      sizes.all (fun n => 0 < n && n ≤ Execution.caseLimit) do
    throw s!"Require the same checked population sizes, each within 1..{Execution.caseLimit}."
  for (name,r) in a.model.roles do
    let some other := b.model.roles.lookup name | throw "Participant names differ."
    unless r.program.toSchemaSet = other.program.toSchemaSet && r.origins == other.origins &&
        literals (a.types.lookup name).get! == literals (b.types.lookup name).get! do
      throw s!"Participant {name} changed schema or nominal types."
  for m in [a.model,b.model] do
    checkAlphabet (m.accepts.map (Flow.Host.schema m))
  return (sizes,Linked.accepted a.model ++ Linked.accepted b.model)

private def flows (a b : Portable.Linked.Policy) : Check (Array Json ⊕ Change) := do
  let (sizes,es) ← flowInputs a b
  let mut checks := #[]
  for size in sizes do
    match explore (Linked.graph a.model b.model size es) with
    | .unresolved why => throw why
    | .checked states edges _ => checks := checks.push (summary size states.length edges)
    | .mismatch path visited edges =>
      let xs := path.mapM fun (i,e) => (flowEvent a e).map (Execution.Input.mk i 0)
      let .ok change := witness ⟨.flow a,.flow b,size⟩ xs visited edges |
        throw "Linked closure requires common role order, no active timers and replayable public moves."
      return .inr change
  return .inl checks

def compare (a b : Portable.Policy) : Check (Array Json ⊕ Change) := do
  match a,b with
  | .ordinary d,.ordinary f => process d f
  | .flow d,.flow f => flows d f
  | .journal ..,_ | _,.journal .. => throw "Standalone receipt journals have open identity histories."
  | _,_ => throw "A process and a flow have different input protocols."

def report (oldFile : String) (out : Check (Array Json ⊕ Change)) : CLI.Result :=
  let info := Json.mkObj [("scope",toJson "typed executions from fresh"),("beforeFile",toJson oldFile),
    ("certified",toJson false),("method",toJson "finite closure"),("contractsCompared",toJson false),
    ("stateLimit",toJson stateLimit),("transitionLimit",toJson edgeLimit),
    ("payloadLimit",toJson payloadLimit)]
  match out with
  | .error why =>
    {text := "Inconclusive. " ++ why,status := "inconclusive",code := 3,
     details := info.mergeObj (Json.mkObj [("reason",toJson why),("changes",.arr #[])])}
  | .ok (.inr c) =>
    {text := c.text,status := "changed",code := 1,details := info.setObjVal! "changes" (.arr #[c.details])}
  | .ok (.inl checks) =>
    let lines := checks.toList.map fun row =>
      let scope := match (row.getObjValD "cases").getNat? with
        | .ok n => s!"Population {n}"
        | _ => "Process"
      scope ++ " checked " ++ (row.getObjValD "states").compress ++ " saved states and " ++
        (row.getObjValD "transitions").compress ++ " transitions."
    {status := "equivalent",details := info.mergeObj (Json.mkObj [("checks",.arr checks),("changes",.arr #[])]),
     text := String.intercalate "\n" (["Equivalent typed executions from fresh."] ++ lines ++
      ["Review written obligations and live migrations separately. No source certificate was produced."])}

end Fox.CLI.Diff.Exact
