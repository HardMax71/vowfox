import Fox.CLI.Output
import Fox.Migration.Review

namespace Fox.CLI.LiveReview
open Lean (toJson Json)
open Fox.Migration Fox.Migration.Cohort Fox.Migration.Review

-- Inspectors can stop a review or supply evidence for a root. Only the
-- roster gate can turn those local proofs into a replacement.
structure Stop where
  reason : String
  pending : Bool
  facts : Json

def held (reason : String) (pending := false) (facts := Json.mkObj []) : Stop :=
  ⟨reason,pending,facts⟩

def Stop.code (s : Stop) : UInt32 := if s.pending then 3 else 1

def Stop.result (s : Stop) : Result :=
  -- Never copy an alleged approval or replacement out of diagnostic data.
  let facts := s.facts.getObj?.toOption.toList.flatMap (·.toList)
  let info := facts.filter fun p => !["replacement","status","exitCode","reason"].contains p.1
  {text := "Keep the whole current edition. " ++ s.reason,
   status := if s.pending then "inconclusive" else "retained", code := s.code,
   details := Json.mkObj (("reason",toJson s.reason) :: info)}

structure Offer where
  ids : List String
  expected : Nat
  target : Nat
  counts : Array Json
  replacement : Json

-- Optional annotations never change the value to which the proof applies.
structure Verdict (P : Offer → Prop) where
  decision : Stop ⊕ {o : Offer // P o}
  guarded : Bool := false
  gap : Option Json := none
  entitlements : Option Json := none

namespace Verdict
variable {P Q : Offer → Prop}

def stop (s : Stop) : Verdict P := {decision := .inl s}
instance : Coe Stop (Verdict P) := ⟨stop⟩

def code (v : Verdict P) : UInt32 :=
  match v.decision with
  | .inl s => s.code
  | .inr _ => 0

def map (v : Verdict P) (h : ∀ o, P o → Q o) : Verdict Q :=
  {v with decision := v.decision.map id (fun o => ⟨o.val,h o.val o.property⟩)}

def Selected (v : Verdict P) (o : Offer) : Prop :=
  ∃ h : P o, v.decision = .inr ⟨o,h⟩

def Produced (run : Check (Verdict P)) (o : Offer) : Prop :=
  ∃ v, run = .ok v ∧ v.Selected o

-- Keep the successful computation itself as evidence when several
-- implementations establish the same public guarantee.
def trace (run : Check (Verdict P)) (h : ∀ o, Produced run o → Q o) : Check (Verdict Q) := do
  match ran : run with
  | .error msg => throw msg
  | .ok v =>
    match eq : v.decision with
    | .inl s => return {v with decision := .inl s}
    | .inr x =>
      return {v with decision := .inr ⟨x.val,h x.val ⟨v,ran,x.property,eq⟩⟩}

private def explanation (r : Result) (contract : Json) : String := Id.run do
  let details := r.details.setObjVal! "entitlements" contract
  let v := (details.getObjValD "witness").getObjValD "violation"
  let .ok name := (v.getObjValD "contract").getStr? | return r.text
  let holder := (details.getObjValD "rootCaseId").compress
  let field := (v.getObjValD "field").getStr?.toOption.getD ""
  return r.text ++ s!" Case {holder} fails {name} on {field}" ++
    s!" ({(v.getObjValD "before").compress} to {(v.getObjValD "after").compress})."

def body (v : Verdict P) : Result :=
  match v.decision with
  | .inl s => v.entitlements.elim s.result fun c =>
    {s.result with
      details := s.result.details.setObjVal! "entitlements" c
      text := explanation s.result c}
  | .inr ⟨o,_⟩ =>
    {status := "eligible"
     text := s!"All {o.ids.length} cases passed. Review edition {o.target} for atomic publication."
     details := Json.mkObj ([("roster",toJson o.ids),("checks",.arr o.counts),
       ("expectedEdition",toJson o.expected),("replacement",o.replacement)] ++
         v.entitlements.toList.map fun c => ("entitlements",c))}

def result (v : Verdict P) (compared : Bool) : Result :=
  let r := v.body
  let details := if v.guarded then r.details.setObjVal! "guardedTemplate" (toJson true) else r.details
  let details := v.gap.elim details (details.setObjVal! "callGapMs")
  {r with details := details.mergeObj (Json.mkObj [("scope",toJson "supplied live population"),
    ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false),
    ("sourceCompared",toJson compared)])}

end Verdict

abbrev Inspect {S : Type} (P : S → Prop) :=
  String → (row : Row S) → Stop ⊕ {_summary : Json // P row.root}

variable {S : Type} [DecidableEq S] {P : S → Prop}

def collect (inspect : Inspect P) (rows : Table (Row S)) :
    Stop ⊕ (List (Evidence P) × Array Json) := Id.run do
  let mut checks : List (Evidence P) := []
  let mut counts := #[]
  for (id,row) in rows do
    if row.root ∈ checks.map Evidence.root then continue
    match inspect id row with
    | .inl stop => return .inl stop
    | .inr proof =>
      checks := ⟨row.root,proof.property⟩ :: checks
      counts := counts.push proof.val
  return .inr (checks,counts)

-- This generic gate records the exact callback, without imposing one
-- wire format on ordinary, journal and linked offers. For mapped rows,
-- LiveLayout.Ready fixes it to reissue and LiveLayout.eligible proves
-- the target edition, ordered roster and recovery of every undo record.
def Passed (ids : List String) (target : Edition) (reviewed current : Rows.Batch (Row S))
    (inspect : Inspect P) (replace : Unit → Check Json) (unused : Unit → Check (List String))
    (o : Offer) : Prop :=
  (ids.isEmpty || ids.any (·.trimAscii.isEmpty)) = false ∧
  ∃ distinct : ids.Nodup, ∃ checks out,
    collect inspect current.rows = .inr (checks,o.counts) ∧ unused () = .ok [] ∧
    Rows.install (Rows.roster ids distinct) Subtype.val reviewed current
      (proposal reviewed.edition target checks) = .installed out ∧
    replace () = .ok o.replacement ∧ o.ids = ids ∧
    o.expected = reviewed.edition.number ∧ o.target = target.number

def gate (ids : List String) (target : Edition) (reviewed current : Rows.Batch (Row S))
    (inspect : Inspect P) (replace : Unit → Check Json)
    (unused : Unit → Check (List String) := fun _ => .ok []) :
    Check (Verdict (Passed ids target reviewed current inspect replace unused)) := do
  if blank : ids.isEmpty || ids.any (·.trimAscii.isEmpty) then
    throw "Supply a nonempty roster of case IDs."
  else if distinct : ids.Nodup then
    let roster := Rows.roster ids distinct
    let some a := Rows.read roster Subtype.val reviewed | throw "Reviewed rows do not match the roster."
    let some b := Rows.read roster Subtype.val current | throw "Current rows do not match the roster."
    unless a.edition == b.edition && roster.keys.all (fun k => Decidable.decide (a.records k = b.records k)) do
      throw "The reviewed edition, revisions or saved values are stale."
    unless target.number > a.edition.number do throw "The target edition must increase."
    match checked : collect inspect current.rows with
    | .inl stop => return .stop stop
    | .inr (checks,counts) =>
      match applied : unused () with
      | .error msg => throw msg
      | .ok (x :: xs) =>
        let missing := x :: xs
        return .stop (held ("No live application found within the search limit for " ++
          String.intercalate ", " missing ++ ".") true
          (Json.mkObj [("unexercised",toJson missing)]))
      | .ok [] =>
        match approved : Rows.install roster Subtype.val reviewed current
            (proposal reviewed.edition target checks) with
        | .unchanged _ => throw "The complete population failed review."
        | .installed out =>
          match made : replace () with
          | .error msg => throw msg
          | .ok payload =>
            let offer := Offer.mk ids reviewed.edition.number target.number counts payload
            return {decision := .inr ⟨offer,by
              exact ⟨by simpa using blank,distinct,checks,out,checked,applied,approved,made,rfl,rfl,rfl⟩⟩}
  else throw "Duplicate roster key."

-- Keep the concrete gate premises available when the continuation
-- argument varies between roots, timed cases, journals and linked flows.
def Through (ids : List String) (number : Nat) (o : Offer) : Prop :=
  ∃ (α : Type) (eq : DecidableEq α) (claim : α → Prop) (edition : Edition)
    (prior current : Rows.Batch (Row α)) (inspect : Inspect claim)
    (make : Unit → Check Json) (unused : Unit → Check (List String)),
    edition.number = number ∧
    Verdict.Produced (@gate α eq claim ids edition prior current inspect make unused) o

def reviewGate (ids : List String) (target : Edition) (reviewed current : Rows.Batch (Row S))
    (inspect : Inspect P) (replace : Unit → Check Json)
    (unused : Unit → Check (List String) := fun _ => .ok []) :
    Check (Verdict (Through ids target.number)) :=
  Verdict.trace (gate ids target reviewed current inspect replace unused) fun _ h =>
    ⟨S,_,P,target,reviewed,current,inspect,replace,unused,rfl,h⟩

-- Retain an equality in Prop when reading a request in a do block.
def observed {α : Type} (x : Check α) : Check {a // x = .ok a} :=
  match x with
  | .error msg => .error msg
  | .ok a => .ok ⟨a,rfl⟩

structure Request where
  ids : List String
  target : Nat
  reviewed : Json
  current : Json

def request (raw : Json) : Check Request := do
  return ⟨← Recorded.readAs raw "roster",← Recorded.readAs raw "targetEdition",
    ← raw.getObjVal? "reviewed",← raw.getObjVal? "current"⟩

end Fox.CLI.LiveReview
