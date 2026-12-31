import Fox.Application.Placement
import Fox.CLI.Ask.Facts
import Fox.CLI.Output

/- One ordinary saved case. Call IDs identify observations, not delivery
   retries. Times share an origin at the supplied snapshot. -/
namespace Fox.CLI.History
open Lean (toJson Json)
open Recorded Flow.Zone

def callLimit := 12
def regionLimit := 4096

structure Call where
  id : String
  event : Json
  claims : List Ask.Fact
  age : Option Nat
  deriving Inhabited

structure Log where
  initial : Json
  calls : Array Call
  edges : List (Nat × Nat)
  zone : Matrix

-- Coordinate 0 is the snapshot. Coordinates 1 through n identify calls.
def Log.call (log : Log) (i : Nat) := log.calls[i-1]!
def Log.indices (log : Log) := List.range' 1 log.calls.size
def Log.pre (log : Log) : Placement.Before := fun i j => log.edges.contains (i,j)

private def readCall (p : DecisionPolicy) (initial row : Json) : Check Call := do
  fieldsOnly row ["id","fromMs","toMs","event","observed","confirmed"]
  let id : String ← readAs row "id"
  if id.trimAscii.isEmpty then throw "Expected a nonempty call ID."
  let event ← row.getObjVal? "event"
  let sample ← decide p false (initial.setObjVal! "event" event)
  match ← observation row "observed", ← observation row "confirmed" with
  | some reply, none =>
    Ask.fullReply sample reply
    discard <| decodeFrame p reply
    let age : Nat ← readAs reply "ageMs"
    let _ : Option Nat ← readAs reply "wakeInMs"
    let _ : Array Json ← readAs reply "answers"
    let decision : String ← readAs reply "decision"
    unless ["commit","reject","idle"].contains decision do throw "Invalid observed decision."
    if decision == "reject" then
      let _ : String ← readAs reply "reason"
    return ⟨id,event,[.observed reply],some age⟩
  | none, some partialReply =>
    -- A partial observation deliberately excludes clock-dependent fields.
    fieldsOnly partialReply ["state","decision","reason","requestPorts","hasRequest"]
    return ⟨id,event,← Ask.facts partialReply sample,none⟩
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
  let mut zone := []
  for row in rows, i in [1:rows.size+1] do
    let call ← readCall p initial row
    if calls.any (fun c : Call => c.id == call.id) then throw s!"Duplicate call ID {call.id}."
    let lo : Nat ← readAs row "fromMs"
    let hi : Nat ← readAs row "toMs"
    if hi < lo then throw s!"Reversed time window for {call.id}."
    calls := calls.push call
    zone := (⟨i,0,hi⟩ : Bound) :: ⟨0,i,-(lo : Int)⟩ :: zone
  let links : Array Json ← fallback data "links" #[]
  let mut edges := []
  for link in links do
    fieldsOnly link ["before","after","minMs","maxMs"]
    let i ← indexOf calls (← readAs link "before")
    let j ← indexOf calls (← readAs link "after")
    if i == j || edges.contains (i,j) then throw "Repeated or reflexive precedence link."
    let lo : Nat ← fallback link "minMs" 0
    let hi : Option Nat ← observation link "maxMs"
    edges := (i,j) :: edges
    zone := ⟨i,j,-(lo : Int)⟩ :: zone
    if let some k := hi then
      if k < lo then throw "Reversed gap bounds."
      zone := ⟨j,i,k⟩ :: zone
  return ⟨initial,calls,edges,zone⟩

end Fox.CLI.History
