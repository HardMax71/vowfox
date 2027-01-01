import Fox.ExtensionProof
import Fox.Migration.Rows
import Fox.Migration.Population
import Fox.Migration.Evidence

open Fox

namespace ChoiceTests
open Fox.Migration.Evidence Fox.Migration.Cohort
-- An old record lost the name of the one recused reviewer. Every pair of
-- explanations permits one shared assignee, yet no assignee covers all three.
abbrev Reviewer := Fin 3
def omitted (_ : Reviewer) := ()
abbrev independent (recused assigned : Reviewer) := recused ≠ assigned

theorem pairwise_insufficient :
    (∀ i j : Reviewer, ∃ t, independent i t ∧ independent j t) ∧
    ¬ Possible omitted independent := by
  refine ⟨by decide,?_⟩
  intro ok
  obtain ⟨t,all⟩ := (common_iff ..).mp ok () ⟨0,rfl⟩
  exact all t rfl rfl

-- The old source or an authenticated supplement can retain the missing fact.
-- This establishes possibility given that fact, not its authenticity.
def alternate : Reviewer → Reviewer
  | 0 => 1
  | _ => 0
theorem with_evidence : Possible id independent :=
  ⟨fun i => some (alternate i),fun h => ⟨_,rfl,(by decide :
    ∀ x : Reviewer, independent x (alternate x)) h⟩⟩

-- Knowing another case can supply what this case alone lost if a business
-- invariant relates them. Its complement uniquely determines this bit.
def paired (hidden : Bool) : Unit × Bool := ((),!hidden)

theorem evidence_from_the_cohort :
    ¬ Possible (fun _ : Bool => ()) Eq ∧ Possible paired Eq := by
  constructor
  · intro ok
    obtain ⟨_,all⟩ := (common_iff ..).mp ok () ⟨false,rfl⟩
    exact Bool.false_ne_true ((all false rfl).trans (all true rfl).symm)
  · exact ⟨fun x => some (!x.2),fun h => ⟨h,by simp [paired],rfl⟩⟩

private def three : Roster Reviewer := ⟨[0,1,2],by decide,by decide⟩
example : menu three three omitted (· != ·) () = [] := by decide
example : menu three three id (· != ·) 1 = [0,2] := by decide
end ChoiceTests

namespace WholeEdition
open Fox.Migration Fox.Migration.Cohort Fox.Migration.Population

private def scope : Roster Bool := ⟨[false,true],by decide,by decide⟩
private def source : Live Bool Saved := ⟨⟨"Desk","before"⟩,
  fun _ => { book := {state := {tag := "Closed"}},undo := [{tag := "Waiting"}]
             enteredAtMs := 0,pending := [],deliveries := [] }⟩
private def change (inverse : Layout) : Proposal Bool Saved Saved :=
  renameAll source.policy ⟨"Desk","after"⟩ ⟨[("Waiting","Submitted")],[]⟩ inverse
    (fun _ _ _ => .pass) (fun _ _ => .pass)
private def offer := change ⟨[("Submitted","Waiting")],[]⟩
private def progressed : Live Bool Saved :=
  {source with records := fun k => {source.records k with enteredAtMs := k.toNat}}

example : install scope source source (change ⟨[],[]⟩) = .retained source := by rfl
example : install scope source source {offer with
    convert := fun k old => if k then none else some old} = .retained source := by rfl
example : install scope source source {offer with
    globalCheck := fun _ _ => .unknown} = .retained source := by rfl
example : install scope source source {offer with
    target := {source.policy with process := "Other"}} = .retained source := by rfl
example : install scope source progressed offer = .retained progressed := by rfl
example : install scope source source {offer with
    localCheck := fun k _ _ => if k then .unknown else .pass} = .retained source := by rfl
example : install scope source source {offer with
    globalCheck := fun _ _ => .fail} = .retained source := by rfl
example : (match install scope source source offer with
    | .retained _ => false
    | .activated out => out.policy == offer.target &&
      [false,true].all fun k => (out.records k).undo == [⟨"Submitted",[]⟩]) = true := by rfl
end WholeEdition

-- Pin the counterexamples to concrete inputs, including the boundary where a
-- neighboring input is still accepted. These tests use no solver output.
private def exposed (src label : String) (bad : Assignment)
    (healthy : Option Assignment := none) : IO Unit := do
  let tree ← IO.ofExcept (Parser.parse src)
  let (_,_,qs) ← IO.ofExcept (Source.bindTrees [tree])
  let checks := qs.filter (·.label.contains label)
  unless checks.any (fun q => !q.witness && q.formula.holds bad) do
    throw <| IO.userError s!"expected an extension counterexample for {label} at {bad}"
  if let some ok := healthy then
    if checks.any (fun q => q.formula.holds ok) then
      throw <| IO.userError s!"spurious extension counterexample for {label} at {ok}"

def extensionProofTests : IO Unit := do
  let retry ← IO.FS.readFile "docs/examples/retry.fox"
  let send := "emit AI.Draft(ticket, attempt = 1)"
  exposed (retry.replace send (send ++ " " ++ send)) "exchange DraftAttempt" [("event_ticket",1)]
  let cancel := "after 5min -> Queued emit AI.Cancel(ticket, attempt)"
  exposed (retry.replace cancel "after 5min -> Queued") "exchange DraftAttempt"
    [("state_ticket",1),("state_attempt",2)]
  let answer := [("state_ticket",1),("state_attempt",2),("event_ticket",1)]
  exposed (retry.replace "matching ticket, attempt" "matching ticket") "exchange DraftAttempt"
    (("event_attempt",1) :: answer) (some (("event_attempt",2) :: answer))
  let delivery ← IO.FS.readFile "docs/examples/delivery.fox"
  let state := [("state_order",1),("state_due",10)]
  exposed (delivery.replace "event.now > due" "event.now >= due") "commitment Deliver"
    (("event_now",10) :: state) (some (("event_now",11) :: state))
  let exclusive := delivery.replace "deadline due inclusive" "deadline due exclusive"
    |>.replace "event.now > due" "event.now >= due"
  exposed exclusive "commitment Deliver"
    (("event_occurred",10) :: ("event_order",1) :: state)
    (some (("event_occurred",9) :: ("event_order",1) :: state))
  let printing ← IO.FS.readFile "docs/examples/printing.fox"
  let narrow := printing.replace "always state.left <= state.total"
    "always state.left <= state.total and state.left <= 99998"
  let balance := [("state_left",99998),("otherCredits",0)]
  exposed narrow "journal Produce Printing amend"
    (("state_total",99998) :: ("quantity",99999) :: balance)
  let credits := ("state_total",100000) :: ("receipt",2) :: balance
  exposed narrow "journal Produce Printing correct" (("quantity",1) :: credits)
    (some (("quantity",3) :: credits))
  exposed narrow "journal Produce Printing reverse" credits
  IO.println "Exchange, commitment and journal counterexamples reproduced"

namespace SuppliedRows
open Fox.Migration Fox.Migration.Cohort

private def ids := ["desk","review"]
private def scope := Rows.roster ids (by decide)
private def old : Rows.Batch Nat := ⟨⟨"Desk","before"⟩,[("desk",2),("review",5)]⟩
private def offer : Proposal {k // k ∈ ids} Nat Nat :=
  { expected := old.policy, target := ⟨"Desk","after"⟩
    convert := fun _ n => some (n+1)
    localCheck := fun _ _ _ => .pass
    globalCheck := fun _ _ => .pass }

private def applyAll := Rows.install (B := Nat) scope Subtype.val old
example : (match applyAll {old with rows := old.rows.reverse} offer with
    | .installed s => (s.records ⟨"desk",by decide⟩,s.records ⟨"review",by decide⟩)
    | .unchanged _ => (0,0)) = (3,6) := by decide

private def keeps (rows : List (String × Nat)) :=
  let now := {old with rows}
  match applyAll now offer with
  | .unchanged b => b.rows == rows
  | .installed _ => false

example : keeps [("desk",2)] := by decide
example : keeps (("review",5)::old.rows) := by decide
example : keeps [("desk",2),("desk",2)] := by decide
example : keeps [("desk",2),("review",6)] := by decide
example : keeps [("unknown",2),("review",5)] := by decide
example : keeps (("extra",3)::old.rows) := by decide
example : Rows.install scope (fun _ => "desk") old old offer = .unchanged old := by rfl
example : applyAll old {offer with globalCheck := fun _ _ => .unknown} = .unchanged old := by rfl
example : applyAll old {offer with localCheck := fun k _ _ =>
    if k.val == "desk" then .pass else .fail} = .unchanged old := by rfl

end SuppliedRows

def main : IO Unit := extensionProofTests
