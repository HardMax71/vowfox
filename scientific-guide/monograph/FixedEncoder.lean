import Joint

/- Suppose one code is chosen before the
   interview. A safe decoder never releases at a timely age on any offset.
   Replace each reading by the most recent first appearance of a code.
   The same replacement works at every interview leaf. -/
namespace FixedEncoder

variable {A : Type} [DecidableEq A] (code : Nat → A)

def latest : Nat → Nat
  | 0 => 0
  | x+1 =>
      if ∀ y < x+1, code y ≠ code (x+1) then x+1 else latest x

def packed (x : Nat) := code (latest code x)

def release (M u : Nat) (a : A) : Prop :=
  ∀ y < M+u+1, code y ≠ a

theorem latest_spec (x : Nat) :
    latest code x ≤ x ∧
    (∀ y < latest code x, code y ≠ packed code x) ∧
    (∀ i ≤ x, ∃ j ≤ latest code x, code j = code i) := by
  unfold packed
  induction x with
  | zero =>
    simp [latest]
  | succ x ih =>
    rw [latest]
    split
    · rename_i h
      exact ⟨Nat.le_refl _,h, fun i hi => ⟨i,hi,rfl⟩⟩
    · rename_i h
      refine ⟨Nat.le_trans ih.1 (Nat.le_succ x),ih.2.1,?_⟩
      intro i hi
      by_cases hix : i ≤ x
      · exact ih.2.2 i hix
      · have eq : i = x+1 := by omega
        subst i
        apply Classical.byContradiction
        intro fail
        apply h
        intro y hy same
        obtain ⟨j,hj,matchCode⟩ := ih.2.2 y (Nat.le_of_lt_succ hy)
        exact fail ⟨j,hj,matchCode.trans same⟩

theorem monotone (x y : Nat) (le : x ≤ y) :
    latest code x ≤ latest code y := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [latest]
    split
    · exact Nat.le_trans ih (Nat.le_trans (latest_spec code _).1 (Nat.le_succ _))
    · exact ih

theorem threshold (M u x : Nat) :
    release code M u (packed code x) ↔ M + u < latest code x := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro low
    exact h _ (Nat.lt_succ_of_le low) rfl
  · intro high y hy
    exact (latest_spec code x).2.1 y (by omega)

theorem safe (M u t b : Nat) (timely : t ≤ M) (error : b ≤ u) :
    ¬release code M u (packed code (t+b)) := by
  rw [threshold]
  exact Nat.not_lt_of_le (Nat.le_trans (latest_spec code _).1 (Nat.add_le_add timely error))

theorem dominates (M u : Nat) (old : A → Prop)
    (ok : ∀ t b, t ≤ M → b ≤ u → ¬old (code (t+b)))
    (x : Nat) (hit : old (code x)) :
    release code M u (packed code x) := by
  rw [threshold]
  obtain ⟨j,hj,same⟩ := (latest_spec code x).2.2 x (Nat.le_refl x)
  apply Nat.lt_of_not_ge
  intro low
  have wait := Joint.must_wait M u (fun y => old (code y)) ok j (Nat.le_trans hj low)
  exact wait (same.symm ▸ hit)

-- A nonmonotone original code repeats 0 at reading 3. The packed code
-- can release there under M=0 and u=1, while the original must withhold.
def testCode (x : Nat) : Bool := x == 2

example : testCode 0 = testCode 3 ∧ packed testCode 0 ≠ packed testCode 3 := by decide
example : release testCode 0 1 (packed testCode 3) := by
  unfold release
  decide
example : ¬release testCode 0 1 (testCode 3) := by
  unfold release
  decide

#print axioms threshold
#print axioms monotone
#print axioms safe
#print axioms dominates
#print axioms Joint.must_wait
#print axioms Joint.twice_count
end FixedEncoder
