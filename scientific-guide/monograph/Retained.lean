import Observation

namespace Observation

/-- The two directions of the retained-word lemma, with the same
    entry signal and the same list (in reverse order) on both sides. -/
theorem retained {X H E O D : Type} (p : Spec X H E O D) (x y : X) :
    Pair p x y ↔ ∃ h w, Hist p h w x ∧ Hist p h w y := by
  constructor
  · exact Pair.shared
  · rintro ⟨_, _, f, g⟩
    exact Hist.paired f g

#print axioms retained
end Observation
