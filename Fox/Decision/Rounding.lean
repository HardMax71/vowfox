namespace Fox

-- Division rounds towards minus infinity here and in Z3, so below zero the shift differs.
def round_down (x d : Int) : Int := (if x < 0 then x + (d - 1) else x) / d
def round_up (x d : Int) : Int := (if x < 0 then x else x + (d - 1)) / d
def round_half_up (x d : Int) : Int := (if x < 0 then x + (d - 1) / 2 else x + d / 2) / d

namespace Core

inductive Rounding where
  | down | up | halfUp
  deriving Inhabited, Repr, DecidableEq, Hashable, Ord

-- Generated range proofs simplify the selected mode before using omega.
@[simp] def Rounding.denote (x d : Int) : Rounding → Int
  | .down => round_down x d | .up => round_up x d | .halfUp => round_half_up x d

def Rounding.symbol : Rounding → String
  | .down => "round_down" | .up => "round_up" | .halfUp => "round_half_up"

def Rounding.all : List Rounding := [.down, .up, .halfUp]

end Core

def roundings := Core.Rounding.all.map Core.Rounding.symbol

-- At divisor two the only nonzero remainder is a tie, on either side of zero.
theorem halves (x : Int) :
    round_down x 2 + round_up x 2 = x ∧ round_half_up x 2 = round_up x 2 := by
  unfold round_down round_up round_half_up
  split <;> omega

private theorem quotient_bounds {d : Int} (pos : 0 < d) (y : Int) :
    y / d * d ≤ y ∧ y < y / d * d + d :=
  (Int.ediv_eq_iff_of_pos pos).mp rfl

-- Every bias used by the three rules is smaller than the divisor.
theorem round_exact (x : Int) {d : Int} (pos : 0 < d) :
    round_down (x*d) d = x ∧ round_up (x*d) d = x ∧ round_half_up (x*d) d = x := by
  have shift (c : Int) (lo : 0 ≤ c) (hi : c < d) : (x*d+c) / d = x := by
    rw [Int.mul_add_ediv_right _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt lo hi, Int.add_zero]
  unfold round_down round_up round_half_up
  by_cases neg : x*d < 0 <;> simp only [neg,ite_false,ite_true,Int.mul_ediv_cancel _ (Int.ne_of_gt pos),
    shift (d-1) (by omega) (by omega), shift (d/2) (by omega) (by omega),
    shift ((d-1)/2) (by omega) (by omega),and_self]

theorem round_mirror {d : Int} (pos : 0 < d) (y : Int) : (d - 1 - y) / d = -(y / d) := by
  rw [Int.ediv_eq_iff_of_pos pos, Int.neg_mul]
  have := quotient_bounds pos y
  omega

-- The bias in the solver's division formula implements truncation towards zero.
theorem round_down_eq_tdiv (x : Int) {d : Int} (pos : 0 < d) : round_down x d = x.tdiv d := by
  unfold round_down
  split
  · rw [show x + (d - 1) = d - 1 - (-x) by omega, round_mirror pos,
        ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  · exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm

theorem round_down_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    round_down x d * d ≤ x ∧ x < round_down x d * d + d := by
  simpa [round_down, Int.not_lt.mpr h] using quotient_bounds pos x

theorem round_up_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    x ≤ round_up x d * d ∧ round_up x d * d < x + d := by
  have := quotient_bounds pos (x + (d - 1))
  simp only [round_up, Int.not_lt.mpr h, ite_false]
  omega

theorem round_half_up_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    2 * x < 2 * (round_half_up x d * d) + d ∧ 2 * (round_half_up x d * d) ≤ 2 * x + d := by
  have := quotient_bounds pos (x + d / 2)
  simp only [round_half_up, Int.not_lt.mpr h, ite_false]
  omega

theorem below_zero {x d : Int} (pos : 0 < d) (h : 0 < x) :
    round_down (-x) d = -round_down x d ∧ round_up (-x) d = -round_up x d ∧
    round_half_up (-x) d = -round_half_up x d := by
  have neg : -x < 0 := by omega
  have not : ¬ x < 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [round_down_eq_tdiv _ pos, round_down_eq_tdiv _ pos, Int.neg_tdiv]
  all_goals
    simp only [round_up, round_half_up, neg, not, ite_true, ite_false, ← round_mirror pos]
    congr 1 <;> omega

end Fox
