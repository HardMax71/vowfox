import Fox.Decision.Normalize

namespace Fox

-- Literal divisors are positive in the source language. These translations
-- let the certificate and Z3 use integer arithmetic on the same inputs.
theorem round_down_eq (x d : Int) (hd : 0 < d) : round_down x d = x / d := by
  lift d to ℕ using hd.le
  simpa [round_down,Core.Rounding.denote,Core.Rounding.apply] using Rat.floor_intCast_div_natCast x d

theorem round_up_eq (x d : Int) (hd : 0 < d) : round_up x d = -((-x) / d) := by
  lift d to ℕ using hd.le
  simpa [round_up,Core.Rounding.denote,Core.Rounding.apply] using Rat.ceil_intCast_div_natCast x d

theorem round_half_up_eq (x d : Int) (hd : 0 < d) :
    round_half_up x d = (2 * x / d + 1) / 2 := by
  lift d to ℕ using hd.le
  change round ((x : ℚ) / (d : Int)) = _
  rw [round_eq_div,← mul_div_assoc,Int.cast_natCast,
    ← Int.cast_ofNat (R := ℚ) (n := 2),← Int.cast_mul,Rat.floor_intCast_div_natCast]

end Fox

namespace Fox.Proof.Normalize
open Expr

-- Only generated query proofs invoke the full normalization.
macro "fox_normalize" : tactic => `(tactic| (
  (try simp only [Expr.and_holds, Expr.or_holds, Expr.neg_holds, truth_iff, Bool.false_eq_true,
    Core.Comparison.correct, Core.Comparison.denote, guardTrue, guardFalse]) <;>
  (try simp [Expr.Holds, Expr.val, lowerBit, upperBit, idBit, revBit,
    round_down_eq, round_up_eq, round_half_up_eq])))

end Fox.Proof.Normalize
