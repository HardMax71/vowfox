import Std

/- A report can be withdrawn by name. Withdrawing an absent name is
   harmless. The only observation is which bands still have support. -/
namespace Retention

variable {K B M : Type} [DecidableEq K]

abbrev Store (K B : Type) := K → Option B

def supports (s : Store K B) (withdrawn : List K) (b : B) :=
  ∃ k, k ∉ withdrawn ∧ s k = some b

variable (keys : List K) (complete : ∀ k, k ∈ keys)
include complete

theorem isolate (s : Store K B) (k : K) (b : B) :
    supports s (keys.filter (· != k)) b ↔ s k = some b := by
  constructor
  · rintro ⟨i,out,eq⟩
    have same : i = k := by simpa [complete] using out
    exact same ▸ eq
  · intro eq
    exact ⟨k,by simp,eq⟩

/-- Equal future support under every withdrawal sequence is exactly
    equality of the current labelled reports, including absent entries. -/
theorem futures (s t : Store K B) :
    (∀ ids b, supports s ids b ↔ supports t ids b) ↔ s = t := by
  constructor
  · intro same
    funext k
    have agree (b : B) : s k = some b ↔ t k = some b := by
      rw [← isolate keys complete,← isolate keys complete]
      exact same _ b
    cases hs : s k with
    | some b => exact ((agree b).mp hs).symm
    | none =>
      cases ht : t k with
      | none => rfl
      | some b => exact hs.symm.trans ((agree b).mpr ht)
  · rintro rfl
    exact fun _ _ => Iff.rfl

theorem exact_requires_identity (save : Store K B → M) (answer : M → List K → B → Prop)
    (correct : ∀ s ids b, answer (save s) ids b ↔ supports s ids b)
    (s t : Store K B) (same : save s = save t) : s = t := by
  apply (futures keys complete s t).mp
  intro ids b
  rw [← correct,← correct,same]

end Retention
