import Fox.Portable.Call

/- Describe the loaded policy's wire vocabulary. These declarations tell a
   host how to form a request. Only decide can say what a case permits. -/
namespace Fox.CLI.Interface
open Lean (Json toJson)
open Portable

private def kind (name : String) (extra : Table Json := []) :=
  Json.mkObj (("kind",toJson name) :: extra)

private def key := kind "key" [("pattern",toJson "^[a-zA-Z0-9_@.-]+$")]

-- Restore surface types before showing bounds. A choice index and scaled
-- units are internal numbers, whereas the caller uses labels and decimals.
private def field (m : Program) (types : Table Node) (ty : String) : Check Json := do
  if ty == Boolean.storage then return kind "boolean"
  let named := fun (j : Json) => j.setObjVal! "type" (toJson ty)
  if let some dom := types.lookup ty then
    if dom.has "|" then return named (kind "choice" [("values",toJson dom.names)])
    let some lo := Decimal.literal (dom.word 2) | throw s!"missing decimal scale for {ty}"
    return named (kind "decimal" [("scale",toJson lo.exponent),
      ("min",toJson (dom.word 2)),("max",toJson (dom.word 4))])
  match m.types.lookup ty with
  | some .key => return named key
  | some .instant => return named (kind "instant" [("unit",toJson "ms"),
      ("min",toJson 0),("max",toJson (2^63-1 : Nat))])
  | some (.number lo hi) => return named (kind "integer" [("min",toJson lo),("max",toJson hi)])
  | none => throw s!"missing type {ty}"

private def fields (m : Program) (types : Table Node) (fs : Fields) : Check Json := do
  return Json.mkObj (← fs.mapM fun (f,t) => do return (f,← field m types t))

private def inlet (mode : String) (args := Json.mkObj []) :=
  Json.mkObj [("mode",toJson mode),("fields",args)]

private structure Ports where
  states : Table Json := []
  events : Table Json := []
  requests : Table Json := []

private def add (ports : Ports) (m : Program) (types : Table Node) (qualify : String → String)
    (mode : String → Option String) (external : String → Bool) : Check Ports := do
  let mut out := ports
  for (tag,fs) in m.states do
    let time := (m.timers.lookup tag).toList.map fun d => ("firstExpiryMs",toJson (d+1))
    let state := Json.mkObj (("fields",← fields m types fs) :: time)
    out := {out with states := (qualify tag,state) :: out.states}
  for (tag,fs) in m.events do
    let some how := mode tag | continue
    out := {out with events := (qualify tag,inlet how (← fields m types fs)) :: out.events}
  for (tag,fs) in m.sinks do
    if external (qualify tag) then
      let item := Json.mkObj [("fields",← fields m types fs)]
      out := {out with requests := (qualify tag,item) :: out.requests}
  if !m.timers.isEmpty then
    out := {out with events := (qualify "wake",inlet "wake") :: out.events}
  return out

private def report (protocol : String) (required : List String) (ports : Ports)
    (extra : Table Json) :=
  Json.mkObj ([("protocol",toJson protocol),
    ("required",toJson required),("states",Json.mkObj ports.states),
    ("events",Json.mkObj ports.events),("requests",Json.mkObj ports.requests)] ++ extra)

private def prior (id : String) : Table Json :=
  [("prior",toJson ["history","checkpoint"]),("scope",toJson [id])]

private def label (version : Option Nat) : Table Json :=
  version.toList.map fun n => ("version",toJson n)

private def single (p : DecisionPolicy) (journal : Option Journal.Spec) : Check Json := do
  let m := p.program
  let ports ← add {} m p.types id (fun _ => some "accept") (fun _ => true)
  let info := ("module",toJson m.name) :: label p.root.policyVersion
  if let some j := journal then
    -- The wire requires a source name. Its authority is decided on the post.
    let actors := (m.events.map fun e => (e.1.splitOn ".").headD "").eraseDups
    let edits := j.roles.map fun (name,_) =>
      let actor := ("actor",kind "choice" [("values",toJson actors)])
      let receipt := if name == "amend" then [] else [("receipt",key)]
      let amount := if name == "reverse" then [] else [("amount",kind "integer" [("min",toJson 0)])]
      (name,inlet "edit" (Json.mkObj (actor :: receipt ++ amount)))
    return report "journal" ["id","event"] {ports with events := edits ++ ports.events}
      (info ++ prior "caseId")
  let undo := if p.machine.canUndo then [("undo",inlet "undo")] else []
  let age := if m.timers.isEmpty then [] else [("ageFields",toJson ["ageMs","ageRangeMs"])]
  return report "ordinary" ["state","event"] {ports with events := undo ++ ports.events} (info ++ age)

-- Linked adjustments use numeric credit positions, unlike standalone IDs.
private def edit (m : Flow.Model) (a name : String) : Json :=
  if name == "undo" then inlet "undo" else
  let options := m.edits.filter fun e => e.role == a && e.kind == name
  let receipt := if name == "amend" then [("values",toJson [0])] else [("min",toJson 1)]
  let amount := if name == "reverse" then [("values",toJson [0])]
    else if options.any (·.amount.isNone) then
      [("min",toJson 1)] ++ ((m.roles.lookup a).bind (·.journal)).toList.map
        (fun j => ("max",toJson j.high))
    else [("values",toJson (options.filterMap (·.amount)))]
  inlet "edit" (Json.mkObj [("receipt",kind "integer" receipt),("amount",kind "integer" amount)])

private def flow (p : Linked.Policy) : Check Json := do
  let m := p.model
  let mut ports := {}
  let mut offers := #[]
  for (a,r) in m.roles do
    let some types := p.types.lookup a | throw s!"missing types for {a}"
    let qualify := fun tag => a ++ "." ++ tag
    let mode := fun tag => if m.accepts.contains (a,tag) then some "accept"
      else if m.offers.any (fun d => d.1 == a && d.2.tag == tag) then some "offer" else none
    ports ← add ports r.program types qualify mode (fun port => (m.links.lookup port).isNone)
    for (aliasName,event) in m.offers do
      if aliasName == a then
        let args ← encodeFieldsBy r.program types r.program.events Linked.keyName event
        offers := offers.push (Json.mkObj [("port",toJson (qualify event.tag)),("fields",args)])
  for (a,name) in (m.edits.map fun e => (e.role,e.kind)).eraseDups do
    ports := {ports with events := (a ++ "." ++ name, edit m a name) :: ports.events}
  let links := m.links.map fun (k,a,port) => (k,toJson (a ++ "." ++ port))
  let names := m.roles.map fun (a,r) => (a,toJson r.program.name)
  return report "flow" ["cases","case","afterMs","event"] ports (label p.version ++ prior "populationId" ++
    [("participants",Json.mkObj names),("sizes",toJson p.sizes),
     ("links",Json.mkObj links),("offers",.arr offers)])

def describe : Portable.Policy → Check Json
  | .ordinary p => single p none
  | .journal p j _ => single p (some j)
  | .flow p => flow p

end Fox.CLI.Interface
