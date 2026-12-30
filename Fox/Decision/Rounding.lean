namespace Fox

-- Division rounds towards minus infinity here and in Z3, so below zero the shift differs.
def round_down (x d : Int) : Int := (if x < 0 then x + (d - 1) else x) / d
def round_up (x d : Int) : Int := (if x < 0 then x else x + (d - 1)) / d
def round_half_up (x d : Int) : Int := (if x < 0 then x + (d - 1) / 2 else x + d / 2) / d

def roundings := ["round_down", "round_up", "round_half_up"]

-- At divisor two the only nonzero remainder is a tie, on either side of zero.
theorem halves (x : Int) :
    round_down x 2 + round_up x 2 = x ∧ round_half_up x 2 = round_up x 2 := by
  unfold round_down round_up round_half_up
  split <;> omega

private theorem split {d : Int} (pos : 0 < d) (y : Int) : y / d * d ≤ y ∧ y < y / d * d + d := by
  exact ⟨Int.ediv_mul_le y (Int.ne_of_gt pos), by simpa [Int.add_mul] using Int.lt_ediv_add_one_mul_self y pos⟩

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
  have left := split pos (d - 1 - y)
  have right := split pos y
  have above : ((d - 1 - y) / d + y / d) * d < 1 * d := by rw [Int.add_mul]; omega
  have below : -1 * d < ((d - 1 - y) / d + y / d) * d := by rw [Int.add_mul]; omega
  have above := Int.lt_of_mul_lt_mul_right above (Int.le_of_lt pos)
  have below := Int.lt_of_mul_lt_mul_right below (Int.le_of_lt pos)
  omega

theorem round_down_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    round_down x d * d ≤ x ∧ x < round_down x d * d + d := by
  simpa [round_down, Int.not_lt.mpr h] using split pos x

theorem round_up_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    x ≤ round_up x d * d ∧ round_up x d * d < x + d := by
  have := split pos (x + (d - 1))
  simp only [round_up, Int.not_lt.mpr h, ite_false]
  omega

theorem round_half_up_meaning {x d : Int} (pos : 0 < d) (h : 0 ≤ x) :
    2 * x < 2 * (round_half_up x d * d) + d ∧ 2 * (round_half_up x d * d) ≤ 2 * x + d := by
  have := split pos (x + d / 2)
  simp only [round_half_up, Int.not_lt.mpr h, ite_false]
  omega

theorem below_zero {x d : Int} (pos : 0 < d) (h : 0 < x) :
    round_down (-x) d = -round_down x d ∧ round_up (-x) d = -round_up x d ∧
    round_half_up (-x) d = -round_half_up x d := by
  have neg : -x < 0 := by omega
  have not : ¬ x < 0 := by omega
  simp only [round_down, round_up, round_half_up, neg, not, ite_true, ite_false, ← round_mirror pos]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

end Fox
