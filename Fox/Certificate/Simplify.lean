import Fox.Decision.Normalize

namespace Fox.Proof.Normalize
open Expr

-- Only generated query proofs invoke the full normalization.
macro "fox_normalize" : tactic => `(tactic| (
  (try simp only [Expr.and_holds, Expr.or_holds, Expr.neg_holds, truth_iff, Bool.false_eq_true,
    holdsEq, holdsNe, holdsLt, holdsLe, holdsGt, holdsGe, guardTrue, guardFalse]) <;>
  (try simp [Expr.Holds, Expr.val, lowerBit, upperBit, idBit, revBit,
    round_down, round_up, round_half_up])))

end Fox.Proof.Normalize
