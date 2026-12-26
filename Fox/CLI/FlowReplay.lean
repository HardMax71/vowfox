import Fox.CLI.Decision
import Fox.CLI.Output

/- One log line is one independent population. A row is an attempted
   host batch, including any timer delivery. The host clock for a case
   advances from its last committed batch. -/
namespace Fox.CLI.FlowReplay
open Lean (Json toJson)
open Recorded Flow

private def endpoint (name : String) : Check Endpoint := do
  let a :: port := name.splitOn "." | throw s!"invalid endpoint {name}"
  if port.isEmpty then throw s!"expected a participant alias in {name}"
  return (a,String.intercalate "." port)

private def participant (v : Verification) (aliasName : String) : Check (Program × Table Node) := do
  let some role := v.model.roles.lookup aliasName | throw s!"unknown participant {aliasName}"
  let some report := v.participants.lookup role.program.name | throw "missing participant snapshot"
  return (role.program,Scalar.literalTypes (← report.snapshot.surface))

private def config (v : Verification) (raw : Json) : Check (Table Endpoint) := do
  fieldsOnly raw ["events"]
  let mut labels := []
  for row in (← (← raw.getObjVal? "events").getArr?) do
    fieldsOnly row ["label","port"]
    let label : String ← readAs row "label"
    if label.isEmpty || (labels.lookup label).isSome then throw s!"empty or duplicate label {label}"
    let ep ← endpoint (← readAs row "port")
    let (m,_) ← participant v ep.1
    unless (ep.2 == "wake" && !m.timers.isEmpty) || v.model.accepts.contains ep ||
        v.model.offers.any (fun (a,e) => (a,e.tag) == ep) ||
        v.model.edits.any (fun edit => (edit.role,edit.kind) == ep) do
      throw s!"undeclared flow input {ep.1}.{ep.2}"
    labels := (label,ep) :: labels
  if labels.isEmpty then throw "missing event mappings"
  return labels

private def delivery (v : Verification) (ep : Endpoint) (fields : Json) (work : Bool) : Check Delivery := do
  let (m,types) ← participant v ep.1
  if !work && ["wake","undo"].contains ep.2 then
    fieldsOnly fields []
    return (ep.1,{tag := if ep.2 == "wake" then "after" else ep.2})
  if !work && ["amend","reverse","correct"].contains ep.2 then
    fieldsOnly fields ["receipt","amount"]
    let i : Nat ← readAs fields "receipt"
    let n : Nat ← readAs fields "amount"
    return (ep.1,⟨ep.2,[("receipt",.num i),("amount",.num n)]⟩)
  let schema := if work then m.sinks else m.events
  let (e,_) ← message types m [] schema ep.2 fields
  return (ep.1,e)

-- Authorize a canonical representative through the same scheduler as
-- Host.dispatch. Apply the admitted input with concrete keys and elapsed
-- time, so later log entries can compare identities and cumulative ages.
private def submit (m : Flow.Model) (pop : Population) (i dt : Nat) (e : Delivery) : Check (Option Batch) := do
  let c := pop[i]!
  let pending := Host.lock m pop
  if pending.isSome && dt != 0 then throw "a pending expiry must run at zero delay"
  let mut candidate := e
  if m.accepts.contains (e.1,e.2.tag) then
    let ep := (e.1,e.2.tag)
    let schema := Host.schema m ep
    let values := e.2.fields.map (fun (_,x) => x.val [])
    candidate := Host.message m ep (Payload.canonical (fixedKeys m) (liveKeys c) schema values)
  let sample := Host.atDelay m c dt
  unless Host.permits m pop pending ⟨i,sample,candidate⟩ do
    throw s!"input {e.1}.{e.2.tag} is not permitted, check timer priority and declared inputs"
  batch m pop i (Host.advance m c dt) e

private def stages (c : Case) := Json.mkObj (c.map fun (name,s) => (name,toJson s.state.tag))

private structure Observations where
  incomplete : Nat := 0
  missingRequests : Nat := 0

private def scenario (v : Verification) (cfg : Table Endpoint) (raw : Json) (exact : Bool) :
    Check (Option String × List String × Observations) := do
  fieldsOnly raw ["key","cases","events"]
  let size : Nat ← readAs raw "cases"
  if size == 0 then throw "empty population"
  Flow.populationLimit v.model size
  let events ← (← raw.getObjVal? "events").getArr?
  if events.isEmpty then throw "missing events"
  let mut pop := initial v.model size
  let mut trace := #[]
  let mut observations : Observations := {}
  for row in events, index in [:events.size] do
    fieldsOnly row ["case","afterMs","name","fields","outcome","states","requests"]
    let k : Nat ← readAs row "case"
    if k == 0 || k > size then throw s!"case {k} outside 1..{size}"
    let dt : Nat ← readAs row "afterMs"
    let name ← readAs row "name"
    let some ep := cfg.lookup name | throw s!"unmapped event {name}"
    let e ← delivery v ep (← fallback row "fields" (Json.mkObj [])) false
    let outcome : String ← readAs row "outcome"
    unless ["commit","blocked"].contains outcome do throw s!"unknown outcome {outcome}"
    let expected ← observation (α := List Request) row "requests"
    let states? ← observation (α := Json) row "states"
    if expected.isNone || states?.isNone then
      if exact then throw s!"event {index+1}: --exact needs states and requests"
      observations := {incomplete := observations.incomplete + 1
                       missingRequests := observations.missingRequests + (if expected.isNone then 1 else 0)}
    let wanted ← (expected.getD []).mapM fun w => do delivery v (← endpoint w.port) w.fields true
    let result ← submit v.model pop (k-1) dt e
    let actual := if result.isSome then "commit" else "blocked"
    let work := (result.map Batch.work).getD []
    if let some committed := result then pop := committed.population
    let tags := stages pop[k-1]!
    trace := trace.push s!"  event {index+1}, case {k} +{dt} ms {name} -> {actual} {tags.compress}"
    if outcome != actual then return (some s!"{name}: expected {outcome}, observed {actual}",trace.toList,observations)
    if let some saved := states? then
      if saved != tags then return (some s!"{name}: expected states {saved.compress}, observed {tags.compress}",trace.toList,observations)
    if expected.isSome && wanted != work then
      let describe := fun ws : List Delivery => String.intercalate ", " (ws.map fun (a,w) => a ++ "." ++ concreteRecord w)
      return (some s!"{name}: expected requests [{describe wanted}], observed [{describe work}]",trace.toList,observations)
  return (none,[],observations)

def replay (v : Verification) (mapping log : String) (exact : Bool) (sink : Diagnostic.Sink) : IO CLI.Result := do
  let cfg ← Diagnostic.withSource mapping "" (sink := sink) do
    IO.ofExcept (Json.parse (← readSource mapping) >>= config v)
  let mut totals : Summary := {}
  let mut incomplete := 0
  let mut seen : Std.HashSet String := {}
  let mut n := 0
  let stream ← IO.FS.Handle.mk log .read
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    n := n+1
    let (key,(mismatch,steps,missing)) ← Diagnostic.withSource log "" (sink := sink) do
      let task : Check (String × Option String × List String × Observations) := do
        let raw ← Json.parse line
        let key : String ← readAs raw "key"
        if key.isEmpty || seen.contains key then throw "empty or duplicate scenario key"
        return (key,← scenario v cfg raw exact)
      IO.ofExcept (task.mapError fun msg => s!"line {n}: {msg}")
    seen := seen.insert key
    if let some msg := mismatch then
      totals := count {totals with deviations := totals.deviations + 1} msg 1 steps
    else
      incomplete := incomplete + missing.incomplete
      totals := {totals with matched := totals.matched + 1
                             unobserved := totals.unobserved + missing.missingRequests}
  let result := replayResult ⟨totals,true,true,none⟩
  let info := result.details.setObjVal! "incompleteEvents" (toJson incomplete)
  if incomplete == totals.unobserved then return {result with details := info}
  return {result with details := info, status := if result.code == 0 then "partial" else result.status
                      text := result.text ++ s!"\nwarning: missing states or requests for {incomplete} events"}
end Fox.CLI.FlowReplay
