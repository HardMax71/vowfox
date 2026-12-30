import Std

/- Deadlines are integers in [lo,hi). The investigator can ask whether an
   exact age q is late. A leaf must protect every remaining deadline. -/
namespace Joint

-- Re-index upward clock errors b by j = u - b. The earliest safe
-- alarm misses gap+j ticks under this offset, for the smallest deadline.
def count (gap : Nat) : Nat → Nat
  | 0 => gap
  | u+1 => count gap u + (gap+u+1)

theorem twice_count (gap u : Nat) :
    2 * count gap u = (u+1)*(2*gap+u) := by
  induction u with
  | zero => simp [count]
  | succ u ih =>
    rw [count,Nat.mul_add,ih,← Nat.add_assoc (2*gap) u 1,Nat.succ_mul (u+1), Nat.mul_succ (u+1) (2*gap+u)]
    omega

-- At a feasible leaf no observation x ≤ M+u can trigger an alarm. The
-- office with deadline M can report x while the true age is ≤ M.
theorem must_wait (M u : Nat) (fires : Nat → Prop)
    (safe : ∀ t b, t ≤ M → b ≤ u → ¬fires (t+b))
    (x : Nat) (early : x ≤ M+u) : ¬fires x := by
  have wait := safe (min M x) (x - M) (by omega) (by omega)
  rwa [show min M x + (x - M) = x by omega] at wait

theorem missed_interval (m M u b t : Nat) (hm : m ≤ M) (hb : b ≤ u) :
    (m < t ∧ t+b ≤ M+u) ↔ m < t ∧ t ≤ m + ((M-m) + (u-b)) := by omega

inductive Interview
  | stop
  | ask (q : Nat) (late onTime : Interview)

def depth : Interview → Nat
  | .stop => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def fits (cap : Nat) : Interview → Nat → Nat → Prop
  | .stop, lo, hi => hi-lo ≤ cap
  | .ask q l r, lo, hi => fits cap l lo (min hi q) ∧ fits cap r (max lo q) hi

/-- Exact interview capacity. The bound also covers empty subintervals
    created by useless questions outside the current candidate set. -/
theorem capacity (cap h lo hi : Nat) :
    (∃ t, depth t ≤ h ∧ fits cap t lo hi) ↔ hi-lo ≤ cap * 2^h := by
  induction h generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one]
    constructor
    · rintro ⟨t,d,ok⟩
      cases t with
      | stop => exact ok
      | ask => simp [depth] at d
    · intro bound
      exact ⟨.stop,Nat.le_refl _,bound⟩
  | succ h ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    constructor
    · rintro ⟨t,d,ok⟩
      cases t with
      | stop =>
        simp only [fits] at ok
        have pos : 0 < 2^h := Nat.pow_pos (by decide)
        have := Nat.le_mul_of_pos_right cap pos
        omega
      | ask q l r =>
        simp only [depth] at d
        rw [fits] at ok
        have left := (ih lo (min hi q)).mp ⟨l,by omega,ok.1⟩
        have right := (ih (max lo q) hi).mp ⟨r,by omega,ok.2⟩
        omega
    · intro bound
      let q := lo + cap * 2^h
      obtain ⟨l,dl,hl⟩ := (ih lo (min hi q)).mpr (by unfold q; omega)
      obtain ⟨r,dr,hr⟩ := (ih (max lo q) hi).mpr (by unfold q; omega)
      exact ⟨.ask q l r,by simp only [depth]; omega,hl,hr⟩

end Joint
