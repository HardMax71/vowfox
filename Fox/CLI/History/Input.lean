import Fox.Application.Evidence
import Fox.CLI.Ask.Facts
import Fox.CLI.Output

/- One ordinary saved case. Call IDs identify observations, not delivery
   retries. Times share an origin at the supplied snapshot. -/
namespace Fox.CLI.History
open Lean (toJson Json)
open Recorded Placement

def callLimit := 256
def regionLimit := 4096

structure Call where
  id : String
  event : Json
  claims : List Ask.Fact
  age : Option Nat
  window : Window
  input : Runtime.Input Record
  keys : Keys

instance : Inhabited Call := ⟨⟨"",.null,[],none,default,.wake,[]⟩⟩

structure Log where
  initial : Json
  calls : Array Call
  links : List Link

-- Coordinate 0 is the snapshot. Coordinates 1 through n identify calls.
def Log.call (log : Log) (i : Nat) := log.calls[i-1]!
def Log.indices (log : Log) := List.range' 1 log.calls.size
def Log.evidence (log : Log) : Evidence :=
  ⟨log.indices,fun i => (log.call i).window,log.links⟩

private def requests (p : DecisionPolicy) (reply : Json) : Check Unit := do
  for work in (← readAs reply "requests" : Array Json) do
    fieldsOnly work ["port","fields"]
    discard <| decodeFields p.program p.types p.program.sinks (← readAs work "port")
      (← work.getObjVal? "fields") [] "requests.fields"

private def answers (p : DecisionPolicy) (reply : Json) : Check Unit := do
  requests p reply
  for saved in (← readAs reply "stack" : Array Json) do
    discard <| saved.getObjVal? "fields"
  for a in (← readAs reply "answers" : Array Json) do
    match (← readAs a "decision" : String) with
    | "commit" =>
      fieldsOnly a ["decision","state","fields","requests"]
      discard <| stateOf p.program p.types [] (← readAs a "state") (← a.getObjVal? "fields")
      requests p a
    | "reject" =>
      fieldsOnly a ["decision","reason"]
      let _ : String ← readAs a "reason"
    | _ => throw "Invalid observed answer."

private def readCall (p : DecisionPolicy) (initial row : Json) : Check Call := do
  fieldsOnly row ["id","fromMs","toMs","event","observed","confirmed"]
  let id : String ← readAs row "id"
  if id.trimAscii.isEmpty then throw "Expected a nonempty call ID."
  let event ← row.getObjVal? "event"
  let lo : Nat ← readAs row "fromMs"
  let hi : Nat ← readAs row "toMs"
  if hi < lo then throw s!"Reversed time window for {id}."
  let decoded ← decodeTurn p (initial.setObjVal! "event" event)
  let some t := Runtime.turn p.machine {frame := decoded.frame} decoded.age decoded.input
    | throw "Invalid decision input."
  let sample ← renderTurn p false decoded t
  match ← observation row "observed", ← observation row "confirmed" with
  | some reply, none =>
    Ask.fullReply sample reply
    discard <| decodeFrame p reply
    let age : Nat ← readAs reply "ageMs"
    let _ : Option Nat ← readAs reply "wakeInMs"
    answers p reply
    let decision : String ← readAs reply "decision"
    unless ["commit","reject","idle"].contains decision do throw "Invalid observed decision."
    if decision == "reject" then
      let _ : String ← readAs reply "reason"
    return ⟨id,event,[.observed reply],some age,⟨lo,hi⟩,decoded.input,decoded.keys⟩
  | none, some partialReply =>
    -- A partial observation deliberately excludes clock-dependent fields.
    fieldsOnly partialReply ["state","decision","reason","requestPorts","hasRequest"]
    return ⟨id,event,← Ask.facts partialReply sample,none,⟨lo,hi⟩,decoded.input,decoded.keys⟩
  | _,_ => throw "Each call needs either a full observed reply or confirmed facts."

private def indexOf (calls : Array Call) (name : String) : Check Nat := do
  let some i := calls.findIdx? (·.id == name) | throw s!"Unknown call ID {name}."
  return i+1

def parse (p : DecisionPolicy) (data : Json) : Check Log := do
  fieldsOnly data ["initial","calls","links"]
  let initial ← data.getObjVal? "initial"
  fieldsOnly initial ["state","fields","ageMs","stack"]
  discard <| decodeFrame p initial
  let _ : Nat ← readAs initial "ageMs"
  let _ ← initial.getObjVal? "fields"
  let _ ← initial.getObjVal? "stack"
  let rows : Array Json ← readAs data "calls"
  if rows.isEmpty then throw "Expected at least one completed call."
  if rows.size > callLimit then throw s!"inconclusive: at most {callLimit} calls per history"
  let mut calls := #[]
  for row in rows do
    let call ← readCall p initial row
    if calls.any (fun c : Call => c.id == call.id) then throw s!"Duplicate call ID {call.id}."
    calls := calls.push call
  let links : Array Json ← fallback data "links" #[]
  let mut edges : List Link := []
  for link in links do
    fieldsOnly link ["before","after","minMs","maxMs"]
    let i ← indexOf calls (← readAs link "before")
    let j ← indexOf calls (← readAs link "after")
    if i == j || edges.any (fun l => l.earlier == i && l.later == j) then throw "Repeated or reflexive precedence link."
    let lo : Nat ← fallback link "minMs" 0
    let hi : Option Nat ← observation link "maxMs"
    if hi.any (· < lo) then throw "Reversed gap bounds."
    edges := ⟨i,j,lo,hi⟩ :: edges
  return ⟨initial,calls,edges.reverse⟩

end Fox.CLI.History
