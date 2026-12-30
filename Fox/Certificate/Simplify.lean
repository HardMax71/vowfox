import Fox.Decision.Denotation

/- Keep these lemmas out of the default simp set. Certificate replay first
   exposes logical connectives at the proposition level. For any remaining
   numeric subexpression, specialize the operator before evaluating its
   arguments. Unfolding val wholesale exposes every arm of a string match. -/
namespace Fox.Proof.Normalize
open Expr
variable (ρ : Assignment) (p x y : Expr)

theorem var (name : String) : val ρ (.var name) = (ρ.lookup name).getD 0 := rfl
theorem num (n : Int) : val ρ (.num n) = n := rfl
theorem truth (b : Bool) : val ρ (.truth b) = if b then 1 else 0 := rfl
theorem choose : val ρ (.choose p x y) = if val ρ p == 1 then val ρ x else val ρ y := rfl
theorem add : val ρ (.op "+" x y) = val ρ x + val ρ y := rfl
theorem sub : val ρ (.op "-" x y) = val ρ x - val ρ y := rfl
theorem mul : val ρ (.op "*" x y) = val ρ x * val ρ y := rfl
theorem down : val ρ (.op "round_down" x y) = round_down (val ρ x) (val ρ y) := rfl
theorem up : val ρ (.op "round_up" x y) = round_up (val ρ x) (val ρ y) := rfl
theorem half : val ρ (.op "round_half_up" x y) = round_half_up (val ρ x) (val ρ y) := rfl
theorem eq : val ρ (.op "==" x y) = if val ρ x == val ρ y then 1 else 0 := rfl
theorem ne : val ρ (.op "!=" x y) = if val ρ x != val ρ y then 1 else 0 := rfl
theorem lt : val ρ (.op "<" x y) = if val ρ x < val ρ y then 1 else 0 := rfl
theorem le : val ρ (.op "<=" x y) = if val ρ x ≤ val ρ y then 1 else 0 := rfl
theorem gt : val ρ (.op ">" x y) = if val ρ x > val ρ y then 1 else 0 := rfl
theorem ge : val ρ (.op ">=" x y) = if val ρ x ≥ val ρ y then 1 else 0 := rfl
theorem both : val ρ (.op "and" x y) = if val ρ x == 1 && val ρ y == 1 then 1 else 0 := rfl
theorem either : val ρ (.op "or" x y) = if val ρ x == 1 || val ρ y == 1 then 1 else 0 := rfl
theorem neg : val ρ (.op "not" x y) = if val ρ x == 1 then 0 else 1 := rfl

theorem lowerBit (c : Prop) [Decidable c] : (0 : Int) ≤ if c then 1 else 0 := by split <;> decide
theorem upperBit (c : Prop) [Decidable c] : (if c then 1 else 0 : Int) ≤ 1 := by split <;> decide

theorem isBit (c : Prop) [Decidable c] : ((if c then 1 else 0 : Int) = 1) ↔ c := by
  by_cases h : c <;> simp [h]
theorem notBit (c : Prop) [Decidable c] : ((if c then 0 else 1 : Int) = 1) ↔ ¬c := by
  by_cases h : c <;> simp [h]
theorem guardTrue (a b : Prop) : (a ∧ True ∨ ¬a ∧ b) ↔ (a ∨ b) := by
  by_cases h : a <;> simp [h]
theorem guardFalse (a b : Prop) : (a ∧ False ∨ ¬a ∧ b) ↔ (¬a ∧ b) := by simp

-- Interpret predicates directly without branching on their numeric encoding.
theorem holdsTrue : (Expr.truth true).Holds ρ := by rfl
theorem holdsFalse : ¬ Expr.Holds (.truth false) ρ := by change ¬ (0 : Int) = 1; decide
theorem holdsLt : Expr.Holds (.op "<" x y) ρ ↔ val ρ x < val ρ y := by
  simp [Expr.Holds, lt]
theorem holdsLe : Expr.Holds (.op "<=" x y) ρ ↔ val ρ x ≤ val ρ y := by
  simp [Expr.Holds, le]
theorem holdsGt : Expr.Holds (.op ">" x y) ρ ↔ val ρ x > val ρ y := by
  simp [Expr.Holds, gt]
theorem holdsGe : Expr.Holds (.op ">=" x y) ρ ↔ val ρ x ≥ val ρ y := by
  simp [Expr.Holds, ge]
theorem holdsEq : Expr.Holds (.op "==" x y) ρ ↔ val ρ x = val ρ y := by
  simp [Expr.Holds, eq]
theorem holdsNe : Expr.Holds (.op "!=" x y) ρ ↔ val ρ x ≠ val ρ y := by
  simp [Expr.Holds, ne]
theorem idBit (i : Int) : ((if i = 1 then 1 else 0) = i) ↔ 0 ≤ i ∧ i ≤ 1 := by
  split <;> omega
theorem revBit (i : Int) : (i = (if i = 1 then 1 else 0)) ↔ 0 ≤ i ∧ i ≤ 1 := by
  rw [eq_comm, idBit]
-- Only the generated query proofs invoke this normalization.
macro "fox_normalize" : tactic => `(tactic| (
  (try simp only [Expr.and_holds, Expr.or_holds, Expr.neg_holds, holdsTrue, holdsFalse,
    holdsEq, holdsNe, holdsLt, holdsLe, holdsGt, holdsGe, guardTrue, guardFalse]) <;>
  (try simp [Expr.Holds, var, num, truth, choose, add, sub, mul, down, up, half,
    eq, ne, lt, le, gt, ge, both, either, neg, isBit, notBit, lowerBit, upperBit, idBit, revBit,
    round_down, round_up, round_half_up])))

end Fox.Proof.Normalize
