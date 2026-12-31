import Fox.Decision.Denotation

/- Separate a whole multiple of the input and one reduced proper fraction.
   Comparing the residual terms by identity then works inside arbitrary sums.
   Rounding towards zero is odd, including on negative refunds. -/
namespace Fox.Equivalence.Fractions

private theorem truncate (a : Int) {d : Int} (pos : 0 < d) :
    round_down a d = a.tdiv d := by
  by_cases h : a < 0
  · have eq := (below_zero pos (show 0 < -a by omega)).1
    have rd : round_down (-a) d = (-a) / d := by rw [round_down,ite_eq_right (by omega : ¬ -a < 0)]
    rw [Int.neg_neg,rd,
        ← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -a), Int.neg_tdiv,Int.neg_neg] at eq
    exact eq
  rw [round_down,ite_eq_right h,Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem cancelDown (x : Int) {d g : Int} (dp : 0 < d) (gp : 0 < g) :
    round_down (x*g) (d*g) = round_down x d := by
  rw [truncate _ (Int.mul_pos dp gp), truncate _ dp, Int.mul_tdiv_mul_of_pos_left _ _ gp]

theorem cancelUp (x : Int) {d g : Int} (dp : 0 < d) (gp : 0 < g) :
    round_up (x*g) (d*g) = round_up x d := by
  have shift (y : Int) {b : Int} (p : 0 < b) : (y + (b-1)) / b = -(-y / b) := by
    rw [show y + (b-1) = b-1-(-y) from by omega, round_mirror p]
  unfold round_up
  by_cases h : x < 0
  · rw [ite_eq_left (Int.mul_neg_of_neg_of_pos h gp), ite_eq_left h,
        Int.mul_ediv_mul_of_pos_left _ _ gp]
  · have nn := Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt gp)
    rw [ite_eq_right (Int.not_lt.mpr nn),ite_eq_right h,shift _ (Int.mul_pos dp gp),
        shift _ dp,← Int.neg_mul, Int.mul_ediv_mul_of_pos_left _ _ gp]

def atom (x : Expr) (k d : Int) : Expr :=
  let g : Int := Int.gcd k d
  .op "round_down" (.op "*" x (.num (k/g))) (.num (d/g))

theorem eval (ρ : Assignment) (x : Expr) (k : Int) {d : Int} (pos : 0 < d) :
    (atom x k d).val ρ = round_down (x.val ρ * k) d := by
  let g : Int := Int.gcd k d
  have gp : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_right k (Int.ne_of_gt pos)
    unfold g
    omega
  have gd : d/g * g = d := Int.ediv_mul_cancel (Int.gcd_dvd_right k d)
  have pd : 0 < d/g :=
    Int.lt_of_mul_lt_mul_right (by rw [Int.zero_mul,gd]; exact pos) (by omega : 0 ≤ g)
  change round_down (x.val ρ * (k/g)) (d/g) = _
  rw [truncate _ pd,truncate _ pos,← Int.mul_tdiv_mul_of_pos_left _ _ gp,
      Int.mul_assoc,Int.ediv_mul_cancel (show g ∣ k from Int.gcd_dvd_left k d),gd]

-- The two numerators must have the same sign. Otherwise the two biases
-- in the rounding definitions need not cancel.
theorem complement (x : Int) {k r n d : Int}
    (pos : 0 < d) (hk : 0 < k) (hr : 0 < r) (sum : k + r = n*d) :
    x*n - round_down (x*r) d = round_up (x*k) d := by
  have eq : x*k + x*r = x*n*d := by rw [← Int.mul_add,sum,Int.mul_assoc]
  by_cases neg : x < 0
  · rw [round_up,ite_eq_left (Int.mul_neg_of_neg_of_pos neg hk),
        round_down,ite_eq_left (Int.mul_neg_of_neg_of_pos neg hr)]
    have cut : x*k = d-1-(x*r+(d-1)) + x*n*d := by omega
    rw [cut,Int.add_mul_ediv_right _ _ (Int.ne_of_gt pos),round_mirror pos]
    omega
  · rw [round_up,ite_eq_right (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega))),
        round_down,ite_eq_right (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))]
    have cut : x*k+(d-1) = d-1-x*r + x*n*d := by omega
    rw [cut,Int.add_mul_ediv_right _ _ (Int.ne_of_gt pos),round_mirror pos]
    omega

private def biased (negative nonnegative x d : Int) : Int :=
  (if x < 0 then x + negative else x + nonnegative) / d

private theorem whole (negative nonnegative x : Int) {k d : Int} (pos : 0 < d) (hk : 0 < k)
    (h : ¬ d ∣ k) :
    x*(k/d) + biased negative nonnegative (x*(k%d)) d =
      biased negative nonnegative (x*k) d := by
  have hr : 0 < k%d := by
    have := Int.emod_nonneg k (Int.ne_of_gt pos)
    have ne : k%d ≠ 0 := fun eq => h (Int.dvd_of_emod_eq_zero eq)
    omega
  have cut : x*k = x*(k/d)*d + x*(k%d) := by
    rw [Int.mul_assoc,← Int.mul_add,Int.ediv_mul_add_emod]
  by_cases neg : x < 0
  · rw [biased,ite_eq_left (Int.mul_neg_of_neg_of_pos neg hr),
        biased,ite_eq_left (Int.mul_neg_of_neg_of_pos neg hk),cut,Int.add_assoc,
        Int.mul_add_ediv_right _ _ (Int.ne_of_gt pos)]
  · rw [biased,ite_eq_right (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega))),
        biased,ite_eq_right (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega))),cut,Int.add_assoc,
        Int.mul_add_ediv_right _ _ (Int.ne_of_gt pos)]

theorem remainder (x : Int) {k d : Int} (pos : 0 < d) (hk : 0 < k) (h : ¬ d ∣ k) :
    x*(k/d) + round_down (x*(k%d)) d = round_down (x*k) d := by
  simpa only [biased,Int.add_zero,round_down] using whole (d-1) 0 x pos hk h

-- Cancelling a common factor leaves a tie on the same side of zero.
-- For negative amounts the bias is (d-1)/2, not d/2.
theorem cancelNearest (x d : Int) {g : Int} (gp : 0 < g) :
    round_half_up (x*g) (d*g) = round_half_up x d := by
  have shift (c : Int) : (x*g + c)/(d*g) = (x + c/g)/d := by
    rw [Int.mul_comm d g,← Int.ediv_ediv_of_nonneg (by omega : 0 ≤ g),
        Int.mul_add_ediv_right _ _ (Int.ne_of_gt gp)]
  have bias (c : Int) : c/2/g = c/g/2 := by
    rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 2),Int.mul_comm 2 g,
        Int.ediv_ediv_of_nonneg (by omega : 0 ≤ g)]
  unfold round_half_up
  by_cases neg : x < 0
  · have cut : d*g-1 = (d-1)*g+(g-1) := by rw [Int.sub_mul,Int.one_mul]; omega
    rw [ite_eq_left (Int.mul_neg_of_neg_of_pos neg gp),ite_eq_left neg,shift,bias,cut,
        Int.mul_add_ediv_right _ _ (Int.ne_of_gt gp),(show (g-1)/g = 0 from Int.ediv_eq_zero_of_lt (by omega) (by omega)),
        Int.add_zero]
  · have nn := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ g)
    rw [ite_eq_right (Int.not_lt.mpr nn),ite_eq_right neg,shift,bias,Int.mul_ediv_cancel _ (by omega)]

theorem reducedNearest (x k : Int) {d : Int} (pos : 0 < d) :
    let g : Int := Int.gcd k d
    round_half_up (x*(k/g)) (d/g) = round_half_up (x*k) d := by
  let g : Int := Int.gcd k d
  have gp : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_right k (Int.ne_of_gt pos)
    unfold g
    omega
  dsimp only
  rw [← cancelNearest _ _ gp, Int.mul_assoc,
      Int.ediv_mul_cancel (show g ∣ k from Int.gcd_dvd_left k d),
      Int.ediv_mul_cancel (show g ∣ d from Int.gcd_dvd_right k d)]

theorem nearestWhole (x : Int) {k d : Int} (pos : 0 < d) (hk : 0 < k) (h : ¬ d ∣ k) :
    x*(k/d) + round_half_up (x*(k%d)) d = round_half_up (x*k) d := by
  exact whole ((d-1)/2) (d/2) x pos hk h

-- With an odd denominator no integer numerator can be exactly halfway.
-- For an even denominator rounding both ties away from zero loses equality.
theorem nearest (x : Int) {k d : Int} (pos : 0 < d) (odd : d % 2 = 1) :
    x - round_half_up (x*(d-k)) d = round_half_up (x*k) d := by
  have shift (y : Int) : round_half_up y d = (y + d/2)/d := by
    unfold round_half_up
    rw [show (d-1)/2 = d/2 by omega,ite_self]
  rw [shift,shift]
  have cut : x*(d-k)+d/2 = d-1-(x*k+d/2)+x*d := by rw [Int.mul_sub]; omega
  rw [cut,Int.add_mul_ediv_right _ _ (Int.ne_of_gt pos),round_mirror pos]
  omega

end Fox.Equivalence.Fractions
