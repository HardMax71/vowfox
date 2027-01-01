import Fox.Decision.Traversal
import Fox.Portable.FlowCheckpoint
import Fox.CLI.Decision
import Fox.Flow.Evidence

namespace Fox.Portable.Linked
open Flow CLI Recorded
open Lean (Json toJson)

structure Policy where
  model : Flow.Model
  source : String
  sizes : List Nat
  types : Table (Table Node)

def prepare (trees : List Node) (source : String) : Check Policy := do
  let (m,claims) ← Flow.bindTrees trees
  if claims.isEmpty then throw "a flow needs at least one assertion"
  let libs := trees.filter (·.kind == "library")
  let mut types := []
  for (aliasName,r) in m.roles do
    let some doc := trees.find? (fun n => n.kind == "unit" && (n.arg 1).text == r.program.name)
      | throw s!"missing source for {aliasName}"
    let root := (← surfaceTrees doc libs).1
    types := (aliasName,Scalar.literalTypes root) :: types
  return ⟨m,source,Flow.sizes claims,types⟩

structure Scope where
  populationId : String
  edition : String
  size : Nat

def scopeOf (size : Nat) (raw : Json) : Check Scope := do
  let value ← raw.getObjVal? "scope"
  fieldsOnly value ["populationId","edition"]
  let populationId : String ← readAs value "populationId"
  let edition : String ← readAs value "edition"
  if populationId.trimAscii.isEmpty || edition.trimAscii.isEmpty then
    throw "$.scope requires a nonempty populationId and edition"
  return ⟨populationId,edition,size⟩

private def format := "vowfox.flow/1"

-- A mix-up check only. The caller authenticates the complete saved value,
-- the order of the case roster, the approved policy and the current edition.
private def stamp (p : Policy) (owner : Scope) (data : String) :=
  toString (hash (format,owner.populationId,owner.edition,owner.size,p.source,data))

def stateFields (p : Policy) (a : String) (s : Record) : Check Json := do
  let m := (p.model.roles.lookup a).get!.program
  encodeFieldsBy m (p.types.lookup a).get! m.states keyName s

private def encodeSlot (p : Policy) (entry : String × Slot) : Check Json := do
  let (a,t) := entry
  let encode := fun s : Record => do
    return Json.arr #[toJson s.tag,← stateFields p a s]
  return .arr #[← encode t.state,toJson t.age,toJson (← t.stack.mapM encode),toJson t.credits]

-- The policy fixes role order within each case. Case order is the host's
-- stable roster. All numeric payloads travel inside an opaque JSON string.
private def payload (p : Policy) (pop : Population) : Check String := do
  let cases ← pop.mapM fun c => do return toJson (← c.mapM (encodeSlot p))
  return (Json.arr cases).compress

private def decodeSlot (p : Policy) (a : String) (r : Role) (row : Json) : Check Slot := do
  let #[current,clock,saved,amounts] ← row.getArr? | throw "invalid participant checkpoint"
  let m := r.program
  let types := (p.types.lookup a).get!
  let decode := fun raw : Json => do
    let #[tag,fields] ← raw.getArr? | throw "invalid participant record"
    return (← stateOf m types [] (← tag.getStr?) fields "$.checkpoint").1
  let state ← decode current
  let age ← clock.getNat?
  if age != 0 && (m.timers.lookup state.tag).isNone then throw "untimed participant has age"
  let frames ← saved.getArr?
  if !frames.isEmpty then
    unless frames.size ≤ 256 && !r.finish.contains state.tag &&
      p.model.edits.any (fun e => e.role == a && e.kind == "undo") do
      throw "invalid participant undo stack"
  let stack ← frames.toList.mapM decode
  let credits : List Int ← Lean.fromJson? amounts
  let slot : Slot := ⟨state,age,stack,credits⟩
  match r.journal with
  | none => unless credits.isEmpty do throw "unexpected participant credits"
  | some j =>
    unless credits.all (fun v => 0 < v && v ≤ j.high) && Journal.audit j state slot.book.credits do
      throw "invalid participant receipt balance"
  return slot

private def readPayload (p : Policy) (size : Nat) (data : String) : Check Population := do
  let rows ← (← Json.parse data).getArr?
  unless rows.size == size do throw "incomplete checkpoint population"
  let pop ← rows.mapM fun raw => do
    let slots ← raw.getArr?
    unless slots.size == p.model.roles.length do throw "incomplete checkpoint case"
    let c ← (p.model.roles.zip slots.toList).mapM fun ((a,r),v) => do
      return (a,← decodeSlot p a r v)
    for forbidden in p.model.avoid do
      if forbidden.all (fun (a,tag) => (c.lookup a).get!.state.tag == tag) then
        throw "forbidden checkpoint combination"
    return c
  unless allowed p.model pop do throw "checkpoint exceeds capacity"
  return pop

def load (p : Policy) (owner : Scope) (raw : Json) : Check Population := do
  fieldsOnly raw ["format","populationId","edition","cases","source","data","check"]
  unless (← readAs raw "format") == format do throw "unsupported flow checkpoint format"
  unless (← readAs raw "populationId") == owner.populationId do throw "checkpoint belongs to another population"
  unless (← readAs raw "edition") == owner.edition do throw "checkpoint belongs to another edition"
  unless (← readAs raw "cases") == owner.size do throw "checkpoint population size changed"
  unless (← readAs raw "source") == p.source do throw "checkpoint source or dependencies changed"
  let data : String ← readAs raw "data"
  unless (← readAs raw "check") == stamp p owner data do throw "flow checkpoint checksum mismatch"
  readPayload p owner.size data

-- Validate the actual round trip before publishing a value. Even two
-- participants with identical visible tags may have different hidden state.
private def checked (p : Policy) (owner : Scope) (pop : Population) (out : Json) : Check Json :=
  match load p owner out with
  | .error msg => .error msg
  | .ok copy => if copy = pop then .ok out else .error "lossy flow checkpoint"

def save (p : Policy) (owner : Scope) (pop : Population) : Check Json := do
  let data ← payload p pop
  checked p owner pop (Json.mkObj [("format",toJson format),("populationId",toJson owner.populationId),
    ("edition",toJson owner.edition),("cases",toJson owner.size),("source",toJson p.source),
    ("data",toJson data),("check",toJson (stamp p owner data))])

private theorem load_checked {p owner pop raw out} (made : checked p owner pop raw = .ok out) :
    load p owner out = .ok pop := by
  cases restored : load p owner raw with
  | error => simp [checked,restored] at made
  | ok copy =>
    simp [checked,restored,apply_ite (· = Except.ok out)] at made
    obtain ⟨same,rfl⟩ := made
    subst copy
    exact restored

theorem load_save {p owner pop out} (made : save p owner pop = .ok out) :
    load p owner out = .ok pop := by
  unfold save at made
  obtain ⟨_,_,ok⟩ := Check.bind_ok made
  exact load_checked ok

/-- Two accepted histories that yield the same saved value under the same
    policy and scope can be interchanged for any future sequence of inputs.
    Previously emitted work is outside this claim. -/
theorem same_future {p owner a b left right out}
    (ha : restore (accept p.model) (initial p.model owner.size) a = .ok left)
    (hb : restore (accept p.model) (initial p.model owner.size) b = .ok right)
    (sa : save p owner left = .ok out) (sb : save p owner right = .ok out)
    (xs : List Input) :
    let step := replayStep p.model owner.size
    let l := turns step a xs
    let r := turns step b xs
    l.1 = r.1 ∧ restore (accept p.model) (initial p.model owner.size) l.2 =
      restore (accept p.model) (initial p.model owner.size) r.2 := by
  have eq := (load_save sa).symm.trans (load_save sb)
  cases eq
  have x := continuation ha xs
  have y := continuation hb xs
  exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩

end Fox.Portable.Linked
