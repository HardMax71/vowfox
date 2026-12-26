import Fox.Recorded
import Fox.Application.Runtime

/- The request describes one turn. Reuse the replay codec and the same
   timer/undo semantics that generated Lean applications call. -/
namespace Fox.CLI
open Lean (Json toJson)
open Recorded

def inputText (path : String) : IO String := do
  if path != "-" then return ← readSource path
  let bytes ← (← IO.getStdin).readBinToEnd
  let some text := String.fromUTF8? bytes | throw <| IO.userError "invalid UTF-8 on stdin"
  return text

def checkedProcess (path : String) (sink : Diagnostic.Sink) : IO Report := do
  let src ← inputText path
  Diagnostic.withSource path src (sink := sink) do
    let snapshot ← loadSnapshot ((System.FilePath.mk path).parent.getD ".") src
    analyzeSnapshot snapshot path (sink := sink)

def runtime (m : Program) : Runtime.Machine Record Record Record where
  run s e := (decideStep m s e).toOption
  reversible s e := ((m.route s.tag e.tag).toOption.map Route.reversible).getD false
  sameStage s t := s.tag == t.tag
  canUndo := m.annotations.any (·.kind == "undo")
  delay s := m.timers.lookup s.tag
  internal e := e.tag == "after"
  expiry := some {tag := "after"}

-- Keep decimal trailing zeroes through JSON clients that parse numbers
-- as floats. The log reader retains its existing numeric-only format.
private def decodeFields (m : Program) (types : Table Node) (schema : Schema)
    (tag : String) (obj : Json) (keys : Keys) : Check (Record × Keys) := do
  let mut raw := obj
  for (field,ty) in (schema.lookup tag).getD [] do
    if let some dom := types.lookup ty then
      if dom.has "decimal" then
        if let .str text := raw.getObjValD field then
          let some price := Decimal.literal text | throw s!"invalid decimal for {field}"
          raw := raw.setObjVal! field (.num price)
  message types m keys schema tag raw

def encodeFields (m : Program) (types : Table Node) (schema : Schema) (keys : Keys)
    (r : Record) : Check Json := do
  let some fields := schema.lookup r.tag | throw s!"unknown output {r.tag}"
  let fmt := Diagnostic.displayFields schema types
  let mut obj := Json.mkObj []
  for (name,expr) in r.fields do
    let some ty := fields.lookup name | throw s!"unknown field {name}"
    let v := expr.val []
    let value ← if m.types.lookup ty == some .key then do
        let some quoted := keys.lookup v | throw s!"missing key for {name}"
        pure (toJson ((quoted.drop 1).dropEnd 1).toString)
      else if ty == Boolean.storage then pure (toJson (v == 1))
      else if (types.lookup ty).isSome then pure (toJson (fmt.field r.tag name v))
      else pure (toJson v)
    obj := obj.setObjVal! name value
  return obj

def recordOf (m : Program) (types : Table Node) (keys : Keys) (schema : Schema)
    (kind : String) (r : Record) : Check Json := do
  return Json.mkObj [(kind,toJson r.tag),("fields",← encodeFields m types schema keys r)]

private def stateOf (m : Program) (types : Table Node) (keys : Keys) (tag : String)
    (fields : Json) : Check (Record × Keys) := do
  let pair ← decodeFields m types m.states tag fields keys
  unless (m.inv tag).holds (pair.1.assignment "state") do throw s!"state violates an invariant of {tag}"
  return pair

structure DecisionPolicy where
  program : Program
  root : Node
  types : Table Node
  machine : Runtime.Machine Record Record Record

def prepareDecision (r : Report) : Check DecisionPolicy := do
  let m := r.program
  if journaled m then throw "unsupported journal decision without a receipt history, use replay"
  let root ← r.snapshot.surface
  return ⟨m,root,Scalar.literalTypes root,runtime m⟩

private def explainTurn (policy : DecisionPolicy) (s e : Record) (age : Nat)
    (answers : List Answer) : Check Json := do
  let mut prior := s
  let mut details := #[]
  for a in answers, i in [:answers.length] do
    let expired := i == 0 && Timed.due policy.machine.delay s age
    let cause := if expired then {tag := "after"} else e
    let reason ← if cause.tag == "undo" then
        pure <| Json.mkObj [("kind",toJson "undo"),("state",toJson prior.tag),
          ("event",toJson "undo"),("contracts",.arr #[])]
      else Branch.explain policy.program policy.root prior cause a
    let why := match i, policy.machine.delay s with
      | 0, some d => reason.mergeObj (Json.mkObj [("ageMs",toJson age),("deadlineMs",toJson d)])
      | _, _ => reason
    details := details.push why
    if let .commit next _ := a then prior := next
  return .arr details

def decide (policy : DecisionPolicy) (explain : Bool) (raw : Json) : Check Json := do
  let ⟨m,_,types,machine⟩ := policy
  fieldsOnly raw ["state","fields","ageMs","event","stack"]
  let state ← readAs raw "state"
  let (s,seen) ← stateOf m types [] state (← fallback raw "fields" (Json.mkObj []))
  let age ← if (m.timers.lookup state).isSome then readAs raw "ageMs" else fallback raw "ageMs" 0
  let mut keys := seen
  let mut stack := #[]
  for saved in (← fallback raw "stack" (#[] : Array Json)) do
    unless machine.canUndo do throw "unexpected undo stack"
    fieldsOnly saved ["state","fields"]
    let (previous,more) ← stateOf m types keys (← readAs saved "state") (← fallback saved "fields" (Json.mkObj []))
    keys := more
    stack := stack.push previous
  let event ← raw.getObjVal? "event"
  let (tag,fields) ← match event with
    | .str name => pure (name,Json.mkObj [])
    | _ => do
      fieldsOnly event ["port","fields"]
      pure (← readAs event "port",← fallback event "fields" (Json.mkObj []))
  let (e,allKeys) ← decodeFields m types (("wake",[]) :: ("undo",[]) :: m.events) tag fields keys
  let input := match tag with
    | "wake" => Runtime.Input.wake
    | "undo" => Runtime.Input.undo
    | _ => Runtime.Input.event e
  let some t := Runtime.turn machine {frame := ⟨s,stack.toList⟩} age input | throw "invalid decision input"
  let stored := recordOf m types allKeys m.states "state"
  let request := recordOf m types allKeys m.sinks "port"
  let mut answers := #[]
  for a in t.answers do
    let row ← match a with
      | .reject code => pure <| Json.mkObj [("decision",toJson "reject"),("reason",toJson code)]
      | .commit next ws => do
        pure <| (← stored next).mergeObj (Json.mkObj [("decision",toJson "commit"),
          ("requests",toJson (← ws.mapM request))])
    answers := answers.push row
  let last := answers.back?.getD (Json.mkObj [("decision",toJson "idle")])
  let final := t.frame.current
  let elapsed := age - t.entered
  let result := (last.mergeObj (← stored final)).mergeObj (Json.mkObj [
    ("ageMs",toJson elapsed),("wakeInMs",toJson ((machine.delay final).map (fun d => d + 1 - elapsed))),
    ("stack",toJson (← t.frame.stack.mapM stored)),("answers",.arr answers),
    ("requests",toJson (← (t.answers.flatMap Result.work).mapM request))])
  if explain then return result.setObjVal! "explanations" (← explainTurn policy s e age t.answers)
  return result

end Fox.CLI
