import Fox.CLI.FlowCoverage
import Fox.CLI.Decision
import Fox.CLI.Output

/- One log line is one independent population. A row is an attempted
   host batch, including any timer delivery. The host clock for a case
   advances from its last committed batch. -/
namespace Fox.CLI.FlowReplay
open Lean (Json toJson)
open Recorded Flow

-- A participant of an inner flow has dots in its own name.
private def endpoint (v : Verification) (name : String) : Check Endpoint := do
  let some (a,_) := v.model.roles.find? fun (a,_) => name.startsWith (a ++ ".")
    | throw s!"expected a participant alias in {name}"
  return (a,(name.drop (a.length+1)).toString)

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
    let ep ← endpoint v (← readAs row "port")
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
  counts : FlowCoverage.Counts := {}
  context : String := ""

private def scenario (v : Verification) (cfg : Table Endpoint) (raw : Json) (exact coverage : Bool) :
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
      observations := {observations with
                       incomplete := observations.incomplete + 1
                       missingRequests := observations.missingRequests + (if expected.isNone then 1 else 0)}
    let wanted ← (expected.getD []).mapM fun w => do delivery v (← endpoint v w.port) w.fields true
    let result ← submit v.model pop (k-1) dt e
    let actual := if result.isSome then "commit" else "blocked"
    let work := (result.map Batch.work).getD []
    let next := (result.map Batch.population).getD pop
    let tags := stages next[k-1]!
    let mismatch := outcome != actual || states?.any (· != tags) || (expected.isSome && wanted != work)
    let mut detail := actual
    if coverage || mismatch then
      let c := Host.advance v.model pop[k-1]! dt
      let (decision,turns) ← FlowCoverage.inspect v.model pop (k-1) c e result
      detail := decision.describe
      if coverage then
        observations := {observations with counts := ← FlowCoverage.record v.model decision turns observations.counts}
    trace := trace.push s!"  event {index+1}, case {k} +{dt} ms {name} -> {detail} {tags.compress}"
    if mismatch then
      let describe := fun ws : List Delivery => String.intercalate ", " (ws.map fun (a,w) => a ++ "." ++ concreteRecord w)
      let reason := if outcome != actual then s!"{name}: expected {outcome}, observed {detail}"
        else if states?.any (· != tags) then s!"{name}: expected states {states?.get!.compress}, observed {tags.compress} ({detail})"
        else s!"{name}: expected requests [{describe wanted}], observed [{describe work}] ({detail})"
      let ports := work.map fun (a,w) => a ++ "." ++ w.tag
      let context := (toJson (stages pop[k-1]!,detail,tags,ports)).compress
      return (some reason,trace.toList,{observations with context})
    pop := next
  return (none,[],observations)

private def reproduce (v : Verification) (cfg : Table Endpoint) (mapping : String)
    (s : Summary) (opts : Repro.Options) (exact : Bool) : IO (Option Repro.Bundle) := do
  let run : Repro.Replay := fun raw => do
    let (msg,steps,obs) ← scenario v cfg raw exact false
    return msg.map (·,steps.length,obs.context)
  let fields : Repro.Fields := fun work name => do
    let ep ← if work then endpoint v name else do
      let some ep := cfg.lookup name | throw s!"unmapped event {name}"
      pure ep
    let (m,_) ← participant v ep.1
    return Repro.keyFields m (if work then m.sinks else m.events) ep.2
  Repro.exportFailures opts v.source v.files mapping s.failures run fields true exact false

def replay (v : Verification) (mapping log : String) (exact coverage : Bool) (sink : Diagnostic.Sink)
    (repro : Option Repro.Options := none) : IO CLI.Result := do
  let (text,cfg) ← Diagnostic.withSource mapping "" (sink := sink) do
    let text ← readSource mapping
    return (text,← IO.ofExcept (Json.parse text >>= config v))
  let mut totals : Summary := {}
  let mut counts : FlowCoverage.Counts := {}
  let mut incomplete := 0
  let mut seen : Std.HashSet String := {}
  let mut n := 0
  let stream ← IO.FS.Handle.mk log .read
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    n := n+1
    let (key,raw,(mismatch,steps,missing)) ← Diagnostic.withSource log "" (sink := sink) do
      let task : Check (String × Json × Option String × List String × Observations) := do
        let raw ← Json.parse line
        let key : String ← readAs raw "key"
        if key.isEmpty || seen.contains key then throw "empty or duplicate scenario key"
        return (key,raw,← scenario v cfg raw exact coverage)
      IO.ofExcept (task.mapError fun msg => s!"line {n}: {msg}")
    seen := seen.insert key
    if let some msg := mismatch then
      totals := count {totals with deviations := totals.deviations + 1} msg 1 steps n (some steps.length)
        (if repro.isSome then some raw else none)
    else
      if coverage then counts := counts.merge missing.counts
      incomplete := incomplete + missing.incomplete
      totals := {totals with matched := totals.matched + 1
                             unobserved := totals.unobserved + missing.missingRequests}
  let bundle ← match repro with
    | none => pure none
    | some opts => reproduce v cfg text totals opts exact
  let mut result := replayResult {summary := totals, checksWork := true, strict := true, repro := bundle}
  if coverage then
    let (text,report) ← IO.ofExcept (FlowCoverage.report v counts)
    result := {result with
      text := result.text ++ "\n" ++ text
      details := result.details.setObjVal! "branchCoverage" report}
  let info := result.details.setObjVal! "incompleteEvents" (toJson incomplete)
  if incomplete == totals.unobserved then return {result with details := info}
  return {result with details := info, status := if result.code == 0 then "partial" else result.status
                      text := result.text ++ s!"\nwarning: missing states or requests for {incomplete} events"}
end Fox.CLI.FlowReplay
