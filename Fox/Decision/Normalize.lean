import Fox.Decision.Denotation

/- Lean derives the operator equations from Expr.val. Keep predicate
   simplification separate so that callers can stop before expanding values. -/
namespace Fox.Proof.Normalize
open Expr
variable (ρ : Assignment) (x y : Expr)

theorem lowerBit (c : Prop) [Decidable c] : (0 : Int) ≤ if c then 1 else 0 := by omega
theorem upperBit (c : Prop) [Decidable c] : (if c then 1 else 0 : Int) ≤ 1 := by omega

theorem guardTrue (a b : Prop) : (a ∧ True ∨ ¬a ∧ b) ↔ (a ∨ b) := by
  simp [or_and_left, Classical.em]
theorem guardFalse (a b : Prop) : (a ∧ False ∨ ¬a ∧ b) ↔ (¬a ∧ b) := by simp

-- Give simp a literal symbol to match for each instance of Comparison.correct.
theorem holdsLt : Expr.Holds (.op "<" x y) ρ ↔ val ρ x < val ρ y :=
  Core.Comparison.correct .lt ρ x y
theorem holdsLe : Expr.Holds (.op "<=" x y) ρ ↔ val ρ x ≤ val ρ y :=
  Core.Comparison.correct .le ρ x y
theorem holdsGt : Expr.Holds (.op ">" x y) ρ ↔ val ρ x > val ρ y :=
  Core.Comparison.correct .gt ρ x y
theorem holdsGe : Expr.Holds (.op ">=" x y) ρ ↔ val ρ x ≥ val ρ y :=
  Core.Comparison.correct .ge ρ x y
theorem holdsEq : Expr.Holds (.op "==" x y) ρ ↔ val ρ x = val ρ y :=
  Core.Comparison.correct .eq ρ x y
theorem holdsNe : Expr.Holds (.op "!=" x y) ρ ↔ val ρ x ≠ val ρ y :=
  Core.Comparison.correct .ne ρ x y

theorem idBit (i : Int) : ((if i = 1 then 1 else 0) = i) ↔ 0 ≤ i ∧ i ≤ 1 := by omega
theorem revBit (i : Int) : (i = (if i = 1 then 1 else 0)) ↔ 0 ≤ i ∧ i ≤ 1 := by
  rw [eq_comm, idBit]

end Fox.Proof.Normalize
