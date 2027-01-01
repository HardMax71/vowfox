import Fox.Decision.Normalize

namespace Fox.Proof.Normalize
open Expr

-- Only generated query proofs invoke the full normalization.
macro "fox_normalize" : tactic => `(tactic| (
  (try simp only [Expr.and_holds, Expr.or_holds, Expr.neg_holds, holdsTrue, holdsFalse,
    holdsEq, holdsNe, holdsLt, holdsLe, holdsGt, holdsGe, guardTrue, guardFalse]) <;>
  (try simp [Expr.Holds, var, num, truth, choose, add, sub, mul, down, up, half,
    eq, ne, lt, le, gt, ge, both, either, neg, isBit, notBit, lowerBit, upperBit, idBit, revBit,
    round_down, round_up, round_half_up])))

end Fox.Proof.Normalize
