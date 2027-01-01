import Fox.Recorded
import Fox.Application.Interpret
import Fox.Application.ClockWindow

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

def decodeFields (m : Program) (types : Table Node) (schema : Schema)
    (tag : String) (obj : Json) (keys : Keys) (path : String) : Check (Record × Keys) :=
  messageAt types m keys schema tag obj (some path)

def encodeFieldsBy (m : Program) (types : Table Node) (schema : Schema) (key : Int → Option String)
    (r : Record) : Check Json := do
  let some fields := schema.lookup r.tag | throw s!"unknown output {r.tag}"
  let fmt := Diagnostic.displayFields schema types
  let mut obj := Json.mkObj []
  for (name,expr) in r.fields do
    let some ty := fields.lookup name | throw s!"unknown field {name}"
    let v := expr.val []
    let value ← if m.types.lookup ty == some .key then do
        let some quoted := key v | throw s!"missing key for {name}"
        pure (toJson ((quoted.drop 1).dropEnd 1).toString)
      else if ty == Boolean.storage then pure (toJson (v == 1))
      else if (types.lookup ty).isSome then pure (toJson (fmt.field r.tag name v))
      else pure (toJson v)
    obj := obj.setObjVal! name value
  return obj

def encodeFields (m : Program) (types : Table Node) (schema : Schema) (keys : Keys) :=
  encodeFieldsBy m types schema (fun v => keys.lookup v)

def recordOf (m : Program) (types : Table Node) (keys : Keys) (schema : Schema)
    (kind : String) (r : Record) : Check Json := do
  return Json.mkObj [(kind,toJson r.tag),("fields",← encodeFields m types schema keys r)]

def stateOf (m : Program) (types : Table Node) (keys : Keys) (tag : String)
    (fields : Json) (path := "$") : Check (Record × Keys) := do
  unless (m.states.lookup tag).isSome do throw s!"{path}.state names an unknown state {tag}"
  let pair ← decodeFields m types m.states tag fields keys (path ++ ".fields")
  unless (m.inv tag).holds (pair.1.assignment "state") do
    throw s!"{path}.fields violates an invariant of {tag}"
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
  return ⟨m,root,Scalar.literalTypes root,m.runtime⟩

def rangeJson (r : ClockWindow.Range) :=
  Json.mkObj [("min",toJson r.low),("max",toJson r.high)]

def millisecondRange (raw : Json) (key : String) : Check ClockWindow.Range := do
  let value ← raw.getObjVal? key
  fieldsOnly value ["min","max"]
  let low : Nat ← (readAs value "min").mapError fun _ =>
    s!"$.{key}.min expects nonnegative integer milliseconds"
  let high : Nat ← (readAs value "max").mapError fun _ =>
    s!"$.{key}.max expects nonnegative integer milliseconds"
  if h : low ≤ high then return ⟨low,high,h⟩
  else throw s!"$.{key}.min exceeds $.{key}.max"

def window (raw : Json) (m : Runtime.Machine Record Record Record)
    (s : Record) : Check (Option {r : ClockWindow.Range //
      ∃ d, m.delay s = some d ∧ r.crosses d = false}) := do
  let obj ← raw.getObj?
  unless obj.contains "ageRangeMs" do return none
  if obj.contains "ageMs" then throw "supply either $.ageMs or $.ageRangeMs"
  match timer : m.delay s with
  | none => throw "$.ageRangeMs requires a timed state"
  | some d =>
    let r ← millisecondRange raw "ageRangeMs"
    if crossing : r.crosses d then
      throw s!"inconclusive: $.ageRangeMs covers both {d} ms (on time) and {d+1} ms (expired). Supply a tighter clock reading."
    else return some ⟨r,d,timer,Bool.eq_false_iff.mpr crossing⟩

private def explainTurn (policy : DecisionPolicy) (s e : Record) (age : Nat)
    (answers : List Answer) (bounds : Option ClockWindow.Range) : Check Json := do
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
      | 0, some d =>
        let elapsed := match bounds with
          | none => ("ageMs",toJson age)
          | some r => ("ageRangeMs",rangeJson r)
        reason.mergeObj (Json.mkObj [elapsed,("deadlineMs",toJson d)])
      | _, _ => reason
    details := details.push why
    if let .commit next _ := a then prior := next
  return .arr details

def replyJson (policy : DecisionPolicy) (keys : Keys) (answers : List Answer)
    (frame : Frame Record) (elapsed : Nat) (bounds : Option ClockWindow.Range := none) : Check Json := do
  let ⟨m,_,types,machine⟩ := policy
  let stored := recordOf m types keys m.states "state"
  let request := recordOf m types keys m.sinks "port"
  let rows ← answers.mapM fun a => match a with
    | .reject code => pure <| Json.mkObj [("decision",toJson "reject"),("reason",toJson code)]
    | .commit next ws => do
      pure <| (← stored next).mergeObj (Json.mkObj [("decision",toJson "commit"),
        ("requests",toJson (← ws.mapM request))])
  let last := rows.getLast?.getD (Json.mkObj [("decision",toJson "idle")])
  let delay := machine.delay frame.current
  let time := match bounds with
    | none => [("ageMs",toJson elapsed),("wakeInMs",toJson (delay.map (fun d => d + 1 - elapsed)))]
    | some r => [("ageRangeMs",rangeJson r),("wakeInRangeMs",toJson (delay.map (fun d => rangeJson (r.remaining d))))]
  return (last.mergeObj (← stored frame.current)).mergeObj (Json.mkObj (time ++ [
    ("stack",toJson (← frame.stack.mapM stored)),("answers",toJson rows),
    ("requests",toJson (← (answers.flatMap Result.work).mapM request))]))

def splitEvent (event : Json) : Check (String × Json) :=
  match event with
    | .str name => pure (name,Json.mkObj [])
    | _ => do
      (fieldsOnly event ["port","fields"]).mapError (fun e => s!"$.event {e}")
      let port ← (readAs event "port").mapError fun _ => "$.event.port expects a port name"
      pure (port,← fallback event "fields" (Json.mkObj []))

def eventFields (raw : Json) : Check (String × Json) := do
  splitEvent (← (raw.getObjVal? "event").mapError fun _ => "missing $.event")

structure FrameData where
  state : String
  fields : Json
  stack : Array Json

def frameData (raw : Json) : Check FrameData := do
  let state ← (readAs raw "state").mapError fun _ => "$.state expects a state name"
  return ⟨state,← fallback raw "fields" (Json.mkObj []),← fallback raw "stack" #[]⟩

def FrameData.decode (data : FrameData) (policy : DecisionPolicy) : Check (Frame Record × Keys) := do
  let ⟨m,_,types,machine⟩ := policy
  let (s,seen) ← stateOf m types [] data.state data.fields
  let mut keys := seen
  let mut stack := #[]
  for saved in data.stack do
    unless machine.canUndo do throw "unexpected undo stack at $.stack"
    let path := s!"$.stack[{stack.size}]"
    (fieldsOnly saved ["state","fields"]).mapError (fun e => s!"{path} {e}")
    let name ← (readAs saved "state").mapError fun _ => s!"{path}.state expects a state name"
    let (previous,more) ← stateOf m types keys name (← fallback saved "fields" (Json.mkObj [])) path
    keys := more
    stack := stack.push previous
  return (⟨s,stack.toList⟩,keys)

def decodeFrame (policy : DecisionPolicy) (raw : Json) : Check (Frame Record × Keys) := do
  (← frameData raw).decode policy

structure EventDecoder where
  codec : Codec
  ports : Schema

def DecisionPolicy.decoder (p : DecisionPolicy) : EventDecoder :=
  ⟨codec p.types p.program,p.program.events⟩

-- Compare the data on which decoding depends once per review. A new
-- source line number leaves a label, a bound and a field order unchanged.
-- Retain declaration order as required by Migration.plan (source tokens)
-- and Conversion.compatible (declarations and public port tables).
structure InputSignature where
  domains : Table Domain
  literals : Table Literal
  ports : Schema
  undo : Bool
  deriving DecidableEq

def DecisionPolicy.signature (p : DecisionPolicy) : InputSignature :=
  ⟨p.program.types,p.types.map (fun (name,n) => (name,literal n)),p.program.events,p.machine.canUndo⟩

structure DecodedEvent where
  event : Record
  keys : Keys
  input : Runtime.Input Record

def EventDecoder.read (d : EventDecoder) (keys : Keys) (event : Json) : Check DecodedEvent := do
  let (tag,fields) ← splitEvent event
  let ports := ("wake",[]) :: ("undo",[]) :: d.ports
  unless (ports.lookup tag).isSome do throw s!"$.event names an unknown port {tag}"
  let (e,allKeys) ← d.codec.read keys ports tag fields (some "$.event.fields")
  if tag = "wake" then return ⟨e,allKeys,.wake⟩
  -- The runtime checks undo capability after clock validation. Rejecting
  -- it here would hide an inconclusive age interval at the deadline.
  if tag = "undo" then return ⟨e,allKeys,.undo⟩
  if tag = "after" then throw "invalid decision input"
  return ⟨e,allKeys,.event e⟩

-- An interval carries the proof needed to apply ClockWindow.uniform.
-- These facts are erased at runtime.
structure DecodedTurn (policy : DecisionPolicy) where
  frame : Frame Record
  keys : Keys
  event : Record
  input : Runtime.Input Record
  age : Nat
  bounds : Option ClockWindow.Range
  admitted : ∀ r, bounds = some r → age = r.high ∧
    ∃ d, policy.machine.delay frame.current = some d ∧ r.crosses d = false

def decodeTurn (policy : DecisionPolicy) (raw : Json) : Check (DecodedTurn policy) := do
  let m := policy.program
  fieldsOnly raw ["state","fields","ageMs","ageRangeMs","event","stack"]
  let (frame,keys) ← decodeFrame policy raw
  let s := frame.current
  let state := s.tag
  let event ← (raw.getObjVal? "event").mapError fun _ => "missing $.event"
  let ⟨e,allKeys,input⟩ ← policy.decoder.read keys event
  if let some r ← window raw policy.machine s then
    return ⟨frame,allKeys,e,input,r.val.high,some r.val,by
      intro _ eq
      cases eq
      exact ⟨rfl,r.property⟩⟩
  let age ← if let some d := m.timers.lookup state then
      (readAs raw "ageMs").mapError fun _ =>
        s!"{state} needs $.ageMs, the nonnegative integer milliseconds since entering {state}. " ++
        s!"The timer first expires at {d+1} ms."
    else (fallback raw "ageMs" 0).mapError fun _ => "$.ageMs expects nonnegative integer milliseconds"
  return ⟨frame,allKeys,e,input,age,none,by simp⟩

def renderTurn (policy : DecisionPolicy) (explain : Bool) (q : DecodedTurn policy)
    (t : Runtime.Turn Record Record) : Check Json := do
  let saved := q.bounds.map (fun r => r.after t.entered)
  let result ← replyJson policy q.keys t.answers t.frame (q.age - t.entered) saved
  if explain then
    let why ← explainTurn policy q.frame.current q.event q.age t.answers q.bounds
    return result.setObjVal! "explanations" why
  return result

-- Migration replay needs the answer boundaries that the wire reply flattens.
def decideTurn (policy : DecisionPolicy) (explain : Bool) (raw : Json) :
    Check (Json × Runtime.Turn Record Record) := do
  let q ← decodeTurn policy raw
  let some t := Runtime.turn policy.machine {frame := q.frame} q.age q.input
    | throw "invalid decision input"
  return (← renderTurn policy explain q t,t)

def decide (policy : DecisionPolicy) (explain : Bool) (raw : Json) : Check Json :=
  (decideTurn policy explain raw).map Prod.fst

end Fox.CLI
