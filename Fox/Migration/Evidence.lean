import Fox.Migration.Cohort

/- A migration is evaluated against every history consistent with the
   evidence it can actually see. A target may allow several alternatives. -/
namespace Fox.Migration.Evidence
open Cohort

variable {History Seen Choice : Type}

/-- Totality is required only on images of possible histories. -/
def Possible (observe : History → Seen) (permitted : History → Choice → Prop) :=
  ∃ select : Seen → Option Choice, ∀ h, ∃ t,
    select (observe h) = some t ∧ permitted h t

def Common (observe : History → Seen) (permitted : History → Choice → Prop) :=
  ∀ s, (∃ h, observe h = s) → ∃ t, ∀ h, observe h = s → permitted h t

theorem common_iff (observe : History → Seen) (permitted : History → Choice → Prop) :
    Possible observe permitted ↔ Common observe permitted := by
  constructor
  · rintro ⟨select,ok⟩ s ⟨first,rfl⟩
    obtain ⟨t,here,_⟩ := ok first
    refine ⟨t,?_⟩
    intro h same
    obtain ⟨u,there,allowed⟩ := ok h
    rw [same,here] at there
    cases there
    exact allowed
  · intro common
    classical
    let choose (s : Seen) :=
      if seen : ∃ h, observe h = s then some (Classical.choose (common s seen)) else none
    refine ⟨choose,fun h => ?_⟩
    have seen : ∃ t, observe t = observe h := ⟨h,rfl⟩
    exact ⟨_,by simp [choose,seen],Classical.choose_spec (common _ seen) h rfl⟩

/-- Apply the intersection condition to actual complete releases. A hidden
    history can constrain the new records beyond what a local check sees. -/
theorem whole_release {K A B : Type} (roster : Roster K)
    (observe : History → Live K A) (rights : History → Live K B → Prop) :
    Possible observe (fun h (p : Proposal K A B) =>
      ∃ out, publish roster (observe h) p = .activated out ∧ rights h out) ↔
    Common observe (fun h (p : Proposal K A B) =>
      ∃ out, (out.edition = p.target ∧ Valid (observe h) p out.records) ∧ rights h out) := by
  rw [common_iff]
  simp only [activated_iff]

/-- Return every choice safe for all histories that give this observation.
    An empty menu signals a conflict only for a possible observation. -/
def menu [DecidableEq Seen] (histories : Roster History) (choices : Roster Choice)
    (observe : History → Seen) (allowed : History → Choice → Bool) (seen : Seen) :=
  choices.keys.filter fun t => histories.keys.all fun h =>
    decide (observe h ≠ seen) || allowed h t

theorem mem_menu [DecidableEq Seen] (histories : Roster History) (choices : Roster Choice)
    (observe : History → Seen) (allowed : History → Choice → Bool) (s : Seen) (t : Choice) :
    t ∈ menu histories choices observe allowed s ↔
      ∀ h, observe h = s → allowed h t = true := by
  simp only [menu, List.mem_filter, choices.complete, true_and, List.all_eq_true,
    histories.complete, forall_const, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · exact fun good h eq => (good h).resolve_left (fun ne => ne eq)
  · intro good h
    by_cases eq : observe h = s
    · exact .inr (good h eq)
    · exact .inl eq

theorem possible_iff_menus [DecidableEq Seen] (histories : Roster History)
    (choices : Roster Choice) (observe : History → Seen) (allowed : History → Choice → Bool) :
    Possible observe (fun h t => allowed h t = true) ↔
      ∀ h ∈ histories.keys, ∃ t, t ∈ menu histories choices observe allowed (observe h) := by
  rw [common_iff]
  simp only [mem_menu]
  constructor
  · exact fun common h _ => common _ ⟨h,rfl⟩
  · rintro ok _ ⟨h,rfl⟩
    exact ok h (histories.complete h)

end Fox.Migration.Evidence
