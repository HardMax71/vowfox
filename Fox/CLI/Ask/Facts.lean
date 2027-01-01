import Fox.Portable.Call

namespace Fox.CLI.Ask
open Lean (toJson Json)
open Recorded

-- A complete list records order and multiplicity. A single named port
-- confirms occurrence and says nothing about the rest of the work.
inductive Fact
  | observed (reply : Json)
  | field (key : String) (value : Json)
  | ports (names : List String)
  | includes (name : String)

-- Reject partial records and command envelopes before treating a mismatch
-- as contrary evidence. The wire evaluator remains the source of the schema.
def fullReply (sampleReply reply : Json) : Check Unit := do
  let fields ← reply.getObj?
  let kind : String ← readAs reply "decision"
  let _ : Array Json ← readAs reply "requests"
  let common := (← sampleReply.getObj?).toList.map Prod.fst |>.erase "reason"
  let required := if kind == "reject" then "reason" :: common else common
  fieldsOnly reply required
  for k in required do
    unless fields.contains k do throw s!"observed needs a complete raw reply, missing {k}"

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
  | .observed expected => expected == reply
  | .field k v => project reply k == some v
  | .ports names => workPorts reply == names.map toJson
  | .includes name => (workPorts reply).contains (toJson name)

def Fact.name : Fact → String
  | .observed _ => "observed"
  | .field key _ => key
  | .ports _ => "requestPorts"
  | .includes _ => "hasRequest"

-- A full observation is one indivisible claim. A partial reply can lose
-- one claim while gaining another, even if both fail the row as a whole.
def lost (claims : List Fact) (a b : Json) :=
  (claims.filter fun f => f.holds a && !f.holds b).map Fact.name

theorem lost_iff {claims : List Fact} {a b : Json} {key : String} :
    key ∈ lost claims a b ↔
      ∃ f ∈ claims, f.holds a = true ∧ f.holds b = false ∧ f.name = key := by
  simp only [lost,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true']
  simp [and_assoc]

-- A silent comparison means every recorded claim retained its truth
-- value. Both candidates could still disagree with that claim.
theorem unchanged_iff {claims : List Fact} {a b : Json} :
    lost claims a b = [] ∧ lost claims b a = [] ↔
      ∀ f ∈ claims, f.holds a = f.holds b := by
  simp only [lost,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,Bool.not_eq_true']
  grind

-- A previously matched row still matches exactly when no fact was lost.
theorem still_matches {claims : List Fact} {a b : Json}
    (before : claims.all (Fact.holds a)) :
    claims.all (Fact.holds b) ↔ lost claims a b = [] := by
  simp only [lost,List.map_eq_nil_iff,List.filter_eq_nil_iff,List.all_eq_true]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro h
  simp [List.all_eq_true.mp before f h]

-- Preserve line numbers even when several answers cite the same meeting.
-- A gain on another line (or another field) cannot cancel a loss.
structure Answer where
  line : Nat
  claims : List Fact
  reply : Nat → Json

def lostLines (answers : List Answer) (i j : Nat) : List Nat :=
  (answers.filter fun a => !(lost a.claims (a.reply i) (a.reply j)).isEmpty).map Answer.line

def unmatchedLines (answers : List Answer) (i : Nat) : List Nat :=
  (answers.filter fun a => !a.claims.all (Fact.holds (a.reply i))).map Answer.line

variable {answers : List Answer} {i j line : Nat}

theorem lostLines_iff :
    line ∈ lostLines answers i j ↔
      ∃ a ∈ answers, a.line = line ∧ ∃ f ∈ a.claims,
        f.holds (a.reply i) = true ∧ f.holds (a.reply j) = false := by
  simp only [lostLines,List.mem_map,List.mem_filter,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,
    lost_iff]
  constructor
  · rintro ⟨a,⟨ha,_,f,hf,x,y,_⟩,hl⟩
    exact ⟨a,ha,hl,f,hf,x,y⟩
  · rintro ⟨a,ha,hl,f,hf,x,y⟩
    exact ⟨a,⟨ha,f.name,f,hf,x,y,rfl⟩,hl⟩

theorem unmatchedLines_iff :
    line ∈ unmatchedLines answers i ↔
      ∃ a ∈ answers, a.line = line ∧ ∃ f ∈ a.claims, f.holds (a.reply i) = false := by
  simp only [unmatchedLines,List.mem_map,List.mem_filter,Bool.not_eq_true',List.all_eq_false]
  grind

end Fox.CLI.Ask
