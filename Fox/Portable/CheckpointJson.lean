import Fox.Decision.Traversal
import Fox.Portable.Checkpoint
import Fox.CLI.Decision

/- Storage belongs to the host. A checkpoint is a trusted snapshot like an
   ordinary frame. The scope and checksum catch accidental substitutions.
   Nothing here authenticates a caller or establishes freshness. -/
namespace Fox.Portable.Receipts
open Lean (Json toJson)
open Journal Recorded CLI

structure Scope where
  caseId : String
  edition : String
  source : String

def scopeOf (source : String) (raw : Json) : Check Scope := do
  let value ← raw.getObjVal? "scope"
  fieldsOnly value ["caseId","edition"]
  let caseId : String ← readAs value "caseId"
  let edition : String ← readAs value "edition"
  if caseId.trimAscii.isEmpty || edition.trimAscii.isEmpty then
    throw "$.scope requires a nonempty caseId and edition"
  return ⟨caseId,edition,source⟩

private def format := "vowfox.journal/1"
private def stamp (scope : Scope) (data : String) :=
  toString (hash (format,scope.caseId,scope.edition,scope.source,data))

private def bare (quoted : String) := ((quoted.drop 1).dropEnd 1).toString

-- Each command retains its exact payload. Ordinary fields follow schema
-- order. An adjustment's actor is uniquely determined by the approved role.
private def encodeRow (p : DecisionPolicy) (keys : Keys) (row : String × Command) :
    Check Json := do
  let id := toJson (bare row.1)
  match row.2 with
  | .ordinary e =>
    let some i := p.program.events.findIdx? (·.1 == e.tag) | throw "unknown journal event"
    let fields ← encodeFields p.program p.types p.program.events keys e
    let values ← e.fields.mapM (fun (name,_) => fields.getObjVal? name)
    return .arr (#[id,toJson i] ++ values.toArray)
  | .adjust kind _ target amount =>
    return .arr #[id,toJson kind,toJson (bare target),toJson amount]

private def decodeRow (p : DecisionPolicy) (j : Spec) (keys : Keys) (row : Json) :
    Check ((String × Command) × Keys) := do
  let rawId :: port :: values := (← row.getArr?).toList | throw "missing journal command"
  let id ← quotedKey "id" (← rawId.getStr?)
  if let .str kind := port then
    let [receipt,number] := values | throw "invalid adjustment"
    let some actor := j.roles.lookup kind | throw "unknown adjustment"
    let amount ← number.getNat?
    let name ← receipt.getStr?
    let target ← if kind == "amend" then do
        unless name.isEmpty do throw "unexpected amendment target"
        pure ""
      else quotedKey "receipt" name
    if amount > j.high || (kind == "reverse") != (amount == 0) then
      throw "invalid adjustment quantity"
    return ((id,.adjust kind actor target amount),keys)
  let some (name,schema) := p.program.events[← port.getNat?]? | throw "unknown event index"
  unless values.length == schema.length do throw "wrong event arity"
  let obj := Json.mkObj ((schema.map Prod.fst).zip values)
  let (e,more) ← decodeFields p.program p.types p.program.events name obj keys "$.checkpoint"
  return ((id,.ordinary e),more)

-- Keep numbers inside an opaque string. A caller using floating-point JSON
-- numbers must not round an old command while copying its checkpoint.
private def payload (p : DecisionPolicy) (c : Checkpoint) (keys : Keys) : Check String := do
  let state ← recordOf p.program p.types keys p.program.states "state" c.state
  let rows ← c.commands.reverse.toArray.mapM (encodeRow p keys)
  return (Json.arr #[state,.arr rows,toJson c.amounts]).compress

private def readPayload (p : DecisionPolicy) (j : Spec) (data : String) : Check (Book × Keys) := do
  let #[saved,entries,credits] := ← (← Json.parse data).getArr? | throw "invalid checkpoint body"
  fieldsOnly saved ["state","fields"]
  let (state,_) ← stateOf p.program p.types [] (← readAs saved "state")
    (← saved.getObjVal? "fields") "$.checkpoint"
  let mut seen : Std.HashSet String := {}
  let mut commands := []
  let mut keys := []
  for row in (← entries.getArr?) do
    let (entry,more) ← decodeRow p j keys row
    if seen.contains entry.1 then throw "duplicate journal id"
    seen := seen.insert entry.1
    commands := entry :: commands
    keys := more
  let c : Checkpoint := ⟨state,commands,← Lean.fromJson? credits⟩
  unless c.amounts.length == (c.receipts j).length do throw "wrong number of receipt amounts"
  let b := c.expand j
  if commands.isEmpty != (state.tag == "fresh") then throw "inconsistent opening state"
  unless Journal.audit j state b.credits do throw "unbalanced receipt journal"
  return (b,keys)

def load (p : DecisionPolicy) (j : Spec) (scope : Scope) (raw : Json) : Check (Book × Keys) := do
  fieldsOnly raw ["format","caseId","edition","source","data","check"]
  unless (← readAs raw "format") == format do throw "unsupported journal checkpoint format"
  unless (← readAs raw "caseId") == scope.caseId do throw "checkpoint belongs to another case"
  unless (← readAs raw "edition") == scope.edition do throw "checkpoint belongs to another edition"
  unless (← readAs raw "source") == scope.source do throw "checkpoint source or dependencies changed"
  let data : String ← readAs raw "data"
  unless (← readAs raw "check") == stamp scope data do throw "journal checkpoint checksum mismatch"
  readPayload p j data

private def exactCopy (x y : Book × Keys) : Prop :=
  x.1.state = y.1.state ∧ x.1.accepted = y.1.accepted ∧ x.1.credits = y.1.credits ∧ x.2 = y.2

private instance (x y : Book × Keys) : Decidable (exactCopy x y) := by
  unfold exactCopy
  infer_instance

-- Check the actual codec on each value before letting the host save it.
-- Include the key dictionary, since future work can mention an earlier key.
private def checked (p : DecisionPolicy) (j : Spec) (scope : Scope)
    (b : Book) (keys : Keys) (out : Json) : Check Json :=
  match load p j scope out with
  | .error msg => .error msg
  | .ok copy => if exactCopy copy (b,keys) then .ok out else .error "lossy journal checkpoint"

def save (p : DecisionPolicy) (j : Spec) (scope : Scope) (b : Book) (keys : Keys) :
    Check Json := do
  let data ← payload p (checkpoint b) keys
  checked p j scope b keys (Json.mkObj [("format",toJson format),("caseId",toJson scope.caseId),
    ("edition",toJson scope.edition),("source",toJson scope.source),
    ("data",toJson data),("check",toJson (stamp scope data))])

private theorem load_checked {p j scope b keys raw out} (made : checked p j scope b keys raw = .ok out) :
    load p j scope out = .ok (b,keys) := by
  cases restored : load p j scope raw with
  | error => simp [checked,restored] at made
  | ok copy =>
    simp [checked,restored,apply_ite (· = Except.ok out)] at made
    obtain ⟨same,rfl⟩ := made
    rcases copy with ⟨⟨s,a,c⟩,k⟩
    cases b
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    exact restored

theorem load_save {p j scope b keys out} (made : save p j scope b keys = .ok out) :
    load p j scope out = .ok (b,keys) := by
  unfold save at made
  obtain ⟨_,_,ok⟩ := Check.bind_ok made
  exact load_checked ok

end Fox.Portable.Receipts
