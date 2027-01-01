import Fox.Decision.Denotation

/- Lean derives the operator equations from Expr.val. Keep predicate
   simplification separate so that callers can stop before expanding values. -/
namespace Fox.Proof.Normalize

theorem lowerBit (c : Prop) [Decidable c] : (0 : Int) ≤ if c then 1 else 0 := by omega
theorem upperBit (c : Prop) [Decidable c] : (if c then 1 else 0 : Int) ≤ 1 := by omega

theorem guardTrue (a b : Prop) : (a ∧ True ∨ ¬a ∧ b) ↔ (a ∨ b) := by
  simp [or_and_left, Classical.em]
theorem guardFalse (a b : Prop) : (a ∧ False ∨ ¬a ∧ b) ↔ (¬a ∧ b) := by simp

theorem idBit (i : Int) : ((if i = 1 then 1 else 0) = i) ↔ 0 ≤ i ∧ i ≤ 1 := by omega
theorem revBit (i : Int) : (i = (if i = 1 then 1 else 0)) ↔ 0 ≤ i ∧ i ≤ 1 := by
  rw [eq_comm, idBit]

end Fox.Proof.Normalize
