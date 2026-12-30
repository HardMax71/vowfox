import Fox.Portable.CheckpointJson
import Fox.Application.Prepared
import Fox.Flow.Evidence
import Fox.Certificate.Source

/- One solver-free call over an immutable policy. The service supplies
   the current frame, committed history or journal checkpoint with every input. -/
namespace Fox.Portable
open Lean (Json toJson)
open CLI Recorded

private def currentRow (raw : Json) (names : List String) : Check Json := do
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

namespace Receipts

private def decode (p : DecisionPolicy) (raw : Json) (keys : Keys) : Check (Post × Keys) := do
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

-- The two ways of restoring a journal share the entire decision and
-- rendering path. A refused command cannot introduce new saved keys.
def turn (p : DecisionPolicy) (j : Journal.Spec) (before : Check (Journal.Book × Keys))
    (row : Json) : Check Turn := do
  let (b,old) ← before
  let (x,keys) ← decode p row old
  let (answer,t) ← submit p.program j b x
  let result ← replyJson p keys [answer] ⟨t.state,[]⟩ 0
  let credits := t.credits.map fun (id,v) =>
    Json.mkObj [("receipt",toJson ((id.drop 1).dropEnd 1).toString),("amount",toJson v)]
  let reply := result.mergeObj (Json.mkObj [("revision",toJson t.accepted.length),
    ("credits",toJson credits)])
  match answer with
  | .reject _ => return ⟨reply,t,old,false⟩
  | .commit .. => return ⟨reply,t,keys,true⟩

theorem resume_saved {p j scope b keys out} (made : save p j scope b keys = .ok out)
    (row : Json) :
    turn p j (load p j scope out) row = turn p j (.ok (b,keys)) row := by
  rw [load_save made]

private def replay (p : DecisionPolicy) (j : Journal.Spec) (history : Array Json) :
    Check (Journal.Book × Keys) := do
  let (posts,keys) ← decodeHistory history (decode p)
  return (← restore (accept p.program j) {} posts,keys)

def call (p : DecisionPolicy) (j : Journal.Spec) (source : String) (raw : Json) : Check Json := do
  let names := ["id","revision","event"]
  fieldsOnly raw ("scope" :: "checkpoint" :: "history" :: names)
  let obj ← raw.getObj?
  let resume := obj.contains "checkpoint"
  if resume == obj.contains "history" then throw "provide exactly one of $.history or $.checkpoint"
  let row ← currentRow raw names
  let scope ← if obj.contains "scope" then some <$> scopeOf source raw else pure none
  let history : Array Json ← if resume then pure #[] else readAs raw "history"
  let prior ← if resume then do
      let some owner := scope | throw "$.checkpoint requires $.scope"
      pure (load p j owner (← raw.getObjVal? "checkpoint"))
    else pure (replay p j history)
  let t ← turn p j prior row
  if let some owner := scope then
    let out ← if resume && !t.committed then raw.getObjVal? "checkpoint"
      else save p j owner t.book t.keys
    return t.reply.setObjVal! "checkpoint" out
  return t.reply.setObjVal! "history" (.arr (if t.committed then history.push row else history))

end Receipts

namespace Linked
open Flow

structure Policy where
  model : Flow.Model
  sizes : List Nat
  types : Table (Table Node)

def prepare (trees : List Node) : Check Policy := do
  let (m,claims) ← Flow.bindTrees trees
  if claims.isEmpty then throw "a flow needs at least one assertion"
  let libs := trees.filter (·.kind == "library")
  let mut types := []
  for (aliasName,r) in m.roles do
    let some doc := trees.find? (fun n => n.kind == "unit" && (n.arg 1).text == r.program.name)
      | throw s!"missing source for {aliasName}"
    let root := (← surfaceTrees doc libs).1
    types := (aliasName,Scalar.literalTypes root) :: types
  return ⟨m,Flow.sizes claims,types⟩

private def decode (p : Policy) (n : Nat) (raw : Json) (keys : Keys) : Check (Input × Keys) := do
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
    return (make {tag := if port == "wake" then "after" else port},keys)
  if ["amend","correct","reverse"].contains port then
    fieldsOnly fields ["receipt","amount"]
    let i : Nat ← readAs fields "receipt"
    let amount : Nat ← readAs fields "amount"
    return (make ⟨port,[("receipt",.num i),("amount",.num amount)]⟩,keys)
  let (e,seen) ← decodeFields r.program (p.types.lookup a).get! r.program.events port fields keys "$.event.fields"
  return (make e,seen)

private def workJson (p : Policy) (keys : Keys) (w : Delivery) : Check Json := do
  let m := (p.model.roles.lookup w.1).get!.program
  let fields ← encodeFields m (p.types.lookup w.1).get! m.sinks keys w.2
  return Json.mkObj [("port",toJson (w.1 ++ "." ++ w.2.tag)),("fields",fields)]

private def stateJson (p : Policy) (keys : Keys) (aliasName : String) (slot : Slot) : Check Json := do
  let m := (p.model.roles.lookup aliasName).get!.program
  let stored := recordOf m (p.types.lookup aliasName).get! keys m.states "state"
  let wake := (m.timers.lookup slot.state.tag).map (fun d => d + 1 - slot.age)
  return (← stored slot.state).mergeObj (Json.mkObj [("ageMs",toJson slot.age),("wakeInMs",toJson wake),
    ("stack",toJson (← slot.stack.mapM stored)),("credits",toJson slot.credits)])

def call (p : Policy) (raw : Json) : Check Json := do
  let names := ["case","afterMs","event"]
  fieldsOnly raw ("history" :: "cases" :: names)
  let size : Nat ← readAs raw "cases"
  unless size > 0 && p.sizes.contains size do throw s!"$.cases must be one of the checked sizes {p.sizes}"
  Flow.populationLimit p.model size
  let history : Array Json ← readAs raw "history"
  let row ← currentRow raw names
  let (xs,priorKeys) ← decodeHistory history (decode p size)
  let (x,keys) ← decode p size row priorKeys
  let pop ← restore (accept p.model) (initial p.model size) xs
  let result ← submit p.model pop x
  let next := Linked.next pop result
  let c := next[x.index]!
  let states := Json.mkObj (c.map fun (a,s) => (a,toJson s.state.tag))
  let records ← c.mapM fun (a,s) => do return (a,← stateJson p keys a s)
  let work ← (Linked.work result).mapM (workJson p keys)
  let mut pending := Json.null
  if let some i := Host.lock p.model next then
    let some who := firstDue p.model next[i]! | throw "missing priority expiry"
    pending := Json.mkObj [("case",toJson (i+1)),("afterMs",toJson 0),("event",toJson (who ++ ".wake"))]
  return Json.mkObj [("decision",toJson (if result.isSome then "commit" else "blocked")),
    ("case",toJson (x.index+1)),("cases",toJson size),("states",states),("records",Json.mkObj records),
    ("finished",toJson (p.model.finished c)),("requests",toJson work),("pendingWake",pending),
    ("history",.arr (if result.isSome then history.push row else history))]

end Linked

inductive Policy where
  | ordinary (p : DecisionPolicy)
  | journal (p : DecisionPolicy) (j : Journal.Spec) (source : String)
  | flow (p : Linked.Policy)

-- Use exactly the source reconstruction functions named by the certificates.
def prepareTrees (doc : Node) (deps : List Node) (sourceId : String) : Check Policy := do
  if doc.kind == "flow" then return .flow (← Linked.prepare (doc :: deps))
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
