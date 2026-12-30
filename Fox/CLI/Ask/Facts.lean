import Fox.Portable.Call

namespace Fox.CLI.Ask
open Lean (toJson Json)
open Recorded

-- A complete list records order and multiplicity. A single named port
-- confirms occurrence and says nothing about the rest of the work.
inductive Fact
  | field (key : String) (value : Json)
  | ports (names : List String)
  | includes (name : String)

private def nonblank (s : String) : Check String := do
  if s.trimAscii.isEmpty then throw "expected a nonempty string"
  return s

def provenance (v : Json) : Check Unit := do
  fieldsOnly v ["kind","ref"]
  let kind : String ← readAs v "kind"
  unless ["client","log"].contains kind do throw "provenance.kind must be client or log"
  discard <| nonblank (← readAs v "ref")

def projections := ["decision","reason","requestPorts","state","finished","wakeInMs"]

def facts (v sampleReply : Json) : Check (List Fact) := do
  fieldsOnly v ("hasRequest" :: projections)
  let mut result := []
  let has := fun key => ((v.getObj?).toOption.any (·.contains key))
  let linked := ((← sampleReply.getObj?).contains "finished")
  if has "reason" && (linked || (has "decision" && v.getObjValD "decision" != toJson "reject")) then
    throw "a reason requires a rejection"
  for (key,value) in (← v.getObj?).toList do
    if key == "requestPorts" then
      let names : List String ← readAs v key
      if has "hasRequest" then throw "choose requestPorts or hasRequest"
      result := .ports (← names.mapM nonblank) :: result
    else if key == "hasRequest" then
      result := .includes (← nonblank (← readAs v key)) :: result
    else
      if key != "reason" && !(← sampleReply.getObj?).contains key then
        throw s!"{key} does not apply to this request"
      match key with
      | "finished" => discard value.getBool?
      | "wakeInMs" => if value != Json.null then discard value.getNat?
      | "decision" =>
        let allowed := if linked then ["commit","blocked"] else ["commit","reject","idle"]
        unless allowed.contains (← value.getStr?) do throw "invalid decision"
      | _ => discard <| nonblank (← value.getStr?)
      result := .field key value :: result
  if result.isEmpty then throw "confirmed needs at least one fact"
  return result

private def workPorts (reply : Json) : List Json :=
  ((reply.getObjValD "requests").getArr?.toOption.getD #[]).toList.map (·.getObjValD "port")

def project (reply : Json) (key : String) : Option Json :=
  if key == "requestPorts" then some (toJson (workPorts reply))
  else (reply.getObjVal? key).toOption

def Fact.holds (reply : Json) : Fact → Bool
  | .field k v => project reply k == some v
  | .ports names => workPorts reply == names.map toJson
  | .includes name => (workPorts reply).contains (toJson name)

end Fox.CLI.Ask
