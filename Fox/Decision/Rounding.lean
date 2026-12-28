namespace Fox

-- Division rounds towards minus infinity here and in Z3, so below zero the shift differs.
def round_down (x d : Int) : Int := (if x < 0 then x + (d - 1) else x) / d
def round_up (x d : Int) : Int := (if x < 0 then x else x + (d - 1)) / d
def round_half_up (x d : Int) : Int := (if x < 0 then x + (d - 1) / 2 else x + d / 2) / d

def roundings := ["round_down", "round_up", "round_half_up"]

private theorem split {d : Int} (pos : 0 < d) (y : Int) : y / d * d ≤ y ∧ y < y / d * d + d := by
  have whole := Int.emod_add_mul_ediv y d
  have low := Int.emod_nonneg y (Int.ne_of_gt pos)
  have high := Int.emod_lt_of_pos y pos
  rw [Int.mul_comm d] at whole
  omega

private theorem mirror {d : Int} (pos : 0 < d) (y : Int) : (d - 1 - y) / d = -(y / d) := by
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
  simp only [round_down, round_up, round_half_up, neg, not, ite_true, ite_false, ← mirror pos]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

end Fox
