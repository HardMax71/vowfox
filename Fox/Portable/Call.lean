import Fox.Portable.CheckpointJson
import Fox.Application.Prepared
import Fox.Portable.FlowCheckpointJson
import Fox.Certificate.Source

/- One solver-free call over an immutable policy. The service supplies
   the current frame, committed history or checkpoint with every input. -/
namespace Fox.Portable
open Lean (Json toJson)
open CLI Recorded

def currentRow (raw : Json) (names : List String) : Check Json := do
  let current ← names.mapM fun k => do return (k,← raw.getObjVal? k)
  return Json.mkObj current

private def decodeHistory (history : Array Json)
    (decode : Json → Keys → Check (α × Keys)) : Check (List α × Keys) := do
  let mut keys := []
  let mut prefixInputs := []
  for row in history, i in [:history.size] do
    let (x,k) ← (decode row keys).mapError fun msg => s!"$.history[{i}]: {msg}"
    prefixInputs := x :: prefixInputs
    keys := k
  return (prefixInputs.reverse,keys)

-- Both protocols accept exactly one source of saved state. A scoped history
-- bootstraps a checkpoint, even when the new input is refused or blocked.
inductive Prior (α : Type) where
  | history (rows : Array Json) (owner : Option α)
  | checkpoint (owner : α) (value : Json)

def priorOf (raw : Json) (scope : Json → Check α) : Check (Prior α) := do
  let obj ← raw.getObj?
  if obj.contains "checkpoint" == obj.contains "history" then
    throw "provide exactly one of $.history or $.checkpoint"
  if obj.contains "checkpoint" then
    unless obj.contains "scope" do throw "$.checkpoint requires $.scope"
    return .checkpoint (← scope raw) (← raw.getObjVal? "checkpoint")
  let owner ← if obj.contains "scope" then some <$> scope raw else pure none
  return .history (← readAs raw "history") owner

def Prior.attach (prior : Prior α) (row reply : Json) (commit : Bool)
    (save : α → Check Json) : Check Json := do
  match prior with
  | .history rows none =>
    return reply.setObjVal! "history" (.arr (if commit then rows.push row else rows))
  | .history _ (some owner) => return reply.setObjVal! "checkpoint" (← save owner)
  | .checkpoint owner old =>
    let out ← if commit then save owner else pure old
    return reply.setObjVal! "checkpoint" out

namespace Receipts

def decode (p : DecisionPolicy) (raw : Json) (keys : Keys) : Check (Post × Keys) := do
  fieldsOnly raw ["id","revision","event"]
  let id : String ← readAs raw "id"
  let rev : Nat ← readAs raw "revision"
  let quoted ← quotedKey "id" id
  let (port,fields) ← eventFields raw
  if ["amend","correct","reverse"].contains port then
    let row : Recorded.Entry := {atMs := 0, name := port, id := some id, revision := some rev, fields}
    let (cmd,k) ← Recorded.command p.types p.program keys port row
    return (⟨quoted,rev,cmd⟩,k)
  let (e,k) ← decodeFields p.program p.types p.program.events port fields keys "$.event.fields"
  return (⟨quoted,rev,.ordinary e⟩,k)

structure Turn where
  reply : Json
  book : Journal.Book
  keys : Keys
  committed : Bool

def render (p : DecisionPolicy) (keys : Keys) (answer : Answer) (t : Journal.Book) : Check Json := do
  let result ← replyJson p keys [answer] ⟨t.state,[]⟩ 0
  let credits := t.credits.map fun (id,v) =>
    Json.mkObj [("receipt",toJson ((id.drop 1).dropEnd 1).toString),("amount",toJson v)]
  return result.mergeObj (Json.mkObj [("revision",toJson t.accepted.length),
    ("credits",toJson credits)])

-- The two ways of restoring a journal share the entire decision and
-- rendering path. A refused command cannot introduce new saved keys.
def turn (p : DecisionPolicy) (j : Journal.Spec) (before : Check (Journal.Book × Keys))
    (row : Json) : Check Turn := do
  let (b,old) ← before
  let (x,keys) ← decode p row old
  let (answer,t) ← submit p.program j b x
  let reply ← render p keys answer t
  match answer with
  | .reject _ => return ⟨reply,t,old,false⟩
  | .commit .. => return ⟨reply,t,keys,true⟩

theorem resume_saved {p j scope b keys out} (made : save p j scope b keys = .ok out)
    (row : Json) :
    turn p j (load p j scope out) row = turn p j (.ok (b,keys)) row := by
  rw [load_save made]

def posts (p : DecisionPolicy) (history : Array Json) : Check (List Post × Keys) :=
  decodeHistory history (decode p)

def replay (p : DecisionPolicy) (j : Journal.Spec) (history : Array Json) :
    Check (Journal.Book × Keys) := do
  let (posts,keys) ← posts p history
  return (← restore (accept p.program j) {} posts,keys)

def priorBook (p : DecisionPolicy) (j : Journal.Spec) : Prior Scope → Check (Journal.Book × Keys)
  | .history rows _ => replay p j rows
  | .checkpoint owner value => load p j owner value

def call (p : DecisionPolicy) (j : Journal.Spec) (source : String) (raw : Json) : Check Json := do
  let names := ["id","revision","event"]
  fieldsOnly raw ("scope" :: "checkpoint" :: "history" :: names)
  let prior ← priorOf raw (scopeOf source)
  let row ← currentRow raw names
  let t ← turn p j (priorBook p j prior) row
  prior.attach row t.reply t.committed (fun owner => save p j owner t.book t.keys)

end Receipts

namespace Linked
open Flow

def decode (p : Policy) (n : Nat) (raw : Json) : Check Input := do
  fieldsOnly raw ["case","afterMs","event"]
  let k : Nat ← readAs raw "case"
  if k == 0 || k > n then throw s!"$.case outside 1..{n}"
  let dt : Nat ← readAs raw "afterMs"
  let (name,fields) ← eventFields raw
  let some (a,r) := p.model.roles.find? fun (a,_) => name.startsWith (a ++ ".")
    | throw s!"unknown participant in {name}"
  let port := (name.drop (a.length+1)).toString
  let make := fun (e : Record) => Input.mk (k-1) dt (a,e)
  if port == "wake" || port == "undo" then
    fieldsOnly fields []
    return make {tag := if port == "wake" then "after" else port}
  if ["amend","correct","reverse"].contains port then
    fieldsOnly fields ["receipt","amount"]
    let i : Nat ← readAs fields "receipt"
    let amount : Nat ← readAs fields "amount"
    return make ⟨port,[("receipt",.num i),("amount",.num amount)]⟩
  let (e,_) ← decodeFields r.program (p.types.lookup a).get! r.program.events port fields [] "$.event.fields"
  return make e

private def workJson (p : Policy) (w : Delivery) : Check Json := do
  let m := (p.model.roles.lookup w.1).get!.program
  let fields ← encodeFieldsBy m (p.types.lookup w.1).get! m.sinks keyName w.2
  return Json.mkObj [("port",toJson (w.1 ++ "." ++ w.2.tag)),("fields",fields)]

def wakeIn (m : Flow.Model) (a : String) (slot : Slot) :=
  ((m.roles.lookup a).get!.program.timers.lookup slot.state.tag).map (fun d => d + 1 - slot.age)

private def stateJson (p : Policy) (a : String) (slot : Slot) : Check Json := do
  let stored := fun s : Record => do
    return Json.mkObj [("state",toJson s.tag),("fields",← stateFields p a s)]
  let wake := wakeIn p.model a slot
  return (← stored slot.state).mergeObj (Json.mkObj [("ageMs",toJson slot.age),("wakeInMs",toJson wake),
    ("stack",toJson (← slot.stack.mapM stored)),("credits",toJson slot.credits)])

def replayRow (p : Policy) (size : Nat) (pop : Population) (row : Json × Nat) :
    Check Population := do
  let x ← (decode p size row.1).mapError fun msg => s!"$.history[{row.2}]: {msg}"
  accept p.model pop x

def replay (p : Policy) (size : Nat) (rows : Array Json) : Check Population :=
  restore (replayRow p size) (initial p.model size) rows.toList.zipIdx

def priorPopulation (p : Policy) (size : Nat) : Prior Scope → Check Population
  | .history rows _ => replay p size rows
  | .checkpoint owner value => load p owner value

def populationOf (p : Policy) (size : Nat) (req : Json) : Check Population := do
  priorPopulation p size (← priorOf req (scopeOf size))

def recordsJson (p : Policy) (c : Case) : Check Json := do
  return Json.mkObj (← c.mapM fun (a,s) => do return (a,← stateJson p a s))

def pendingJson : Option (Nat × String) → Json
  | none => .null
  | some (i,who) => Json.mkObj [("case",toJson (i+1)),("afterMs",toJson 0),("event",toJson (who ++ ".wake"))]

structure Turn where
  reply : Json
  population : Population
  committed : Bool

def render (p : Policy) (size : Nat) (x : Input) (o : Observation) : Check Json := do
  let states := Json.mkObj (o.records.map fun (a,s) => (a,toJson s.state.tag))
  let records ← recordsJson p o.records
  let work ← o.requests.mapM (workJson p)
  let pending := pendingJson o.pending
  return Json.mkObj [("decision",toJson (if o.committed then "commit" else "blocked")),
    ("case",toJson (x.index+1)),("cases",toJson size),("states",states),("records",records),
    ("finished",toJson o.finished),("requests",toJson work),("pendingWake",pending)]

def turn (p : Policy) (size : Nat) (before : Check Population) (row : Json) : Check Turn := do
  let pop ← before
  let x ← decode p size row
  let (result,next) := attempt p.model pop x
  let o ← result
  let reply ← render p size x o
  return ⟨reply,next,o.committed⟩

theorem resume_saved {p owner pop out} (made : save p owner pop = .ok out) (row : Json) :
    turn p owner.size (load p owner out) row = turn p owner.size (.ok pop) row := by
  rw [load_save made]

def call (p : Policy) (raw : Json) : Check Json := do
  let names := ["case","afterMs","event"]
  fieldsOnly raw ("scope" :: "checkpoint" :: "history" :: "cases" :: names)
  let size : Nat ← readAs raw "cases"
  unless size > 0 && p.sizes.contains size do throw s!"$.cases must be one of the checked sizes {p.sizes}"
  Flow.populationLimit p.model size
  let prior ← priorOf raw (scopeOf size)
  let row ← currentRow raw names
  let t ← turn p size (priorPopulation p size prior) row
  prior.attach row t.reply t.committed (fun owner => save p owner t.population)

end Linked

inductive Policy where
  | ordinary (p : DecisionPolicy)
  | journal (p : DecisionPolicy) (j : Journal.Spec) (source : String)
  | flow (p : Linked.Policy)

-- Use exactly the source reconstruction functions named by the certificates.
def prepareTrees (doc : Node) (deps : List Node) (sourceId : String) : Check Policy := do
  if doc.kind == "flow" then return .flow (← Linked.prepare (doc :: deps) sourceId)
  let m ← Source.exampleProgram (doc :: deps)
  let root := (← surfaceTrees doc deps).1
  let p : DecisionPolicy := ⟨m,root,Scalar.literalTypes root,Prepared.machine m⟩
  match ← Journal.resolve m (← Duty.collect m) with
  | some j => return .journal p j sourceId
  | none => return .ordinary p

def prepare (source : String) (files : List String) : Check Policy := do
  let (doc,deps) ← Snapshot.trees ⟨source,files⟩
  prepareTrees doc deps (toString (hash (source,files)))

def Policy.decide (policy : Policy) (input : Json) (explain := false) : Check Json := do
  match policy with
  | .ordinary p => CLI.decide p explain input
  | .journal p j sourceId =>
    if explain then throw "unsupported --explain for journals"
    Receipts.call p j sourceId input
  | .flow p =>
    if explain then throw "unsupported --explain for flows"
    Linked.call p input

-- This is the computation used by the wire adapter, including validation,
-- the complete reply, and all error results on already parsed JSON.
theorem ordinary_eq (m : Program) (root : Node) (types : Table Node) (input : Json) (explain : Bool) :
    (Policy.ordinary ⟨m,root,types,Prepared.machine m⟩).decide input explain =
      CLI.decide ⟨m,root,types,m.runtime⟩ explain input := by
  rw [Prepared.correct]
  rfl

end Fox.Portable
