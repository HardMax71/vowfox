import Residual

/- Reading the completion bit of any one child distinguishes every subset.
   Reordering is a separate question, governed by the visible result. -/
namespace Parallel
open Residual

-- An event names the child. Return whether this is a duplicate, then
-- remember that child as complete. No child is named twice in prefix.
def duplicate : Requirement Nat Bool := fun h k => decide (k ∈ h)
def prefixAt (n mask : Nat) := (List.range n).filter mask.testBit

theorem distinguish {n i j : Nat} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (same : ∀ k < n, duplicate (prefixAt n i) k = duplicate (prefixAt n j) k) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have eq := same k hk
    simpa [duplicate,prefixAt,hk] using eq
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi h),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj h)]

private theorem map_unique (code : Nat → String) (xs : List Nat) (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, code i = code j → i = j) : (xs.map code).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨miss,sub⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih sub (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    exact miss ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)

-- Only prefixes of length at most n, with IDs in [0,n), are needed.
-- Even the immediately following distinguishing query can use those IDs.
theorem required (n : Nat) (m : Control Nat Bool) (meets : ∀ i < 2 ^ n, ∀ k < n,
      m.emit (m.state (prefixAt n i)) k = duplicate (prefixAt n i) k) :
    2 ^ n ≤ m.names.length := by
  let code := fun i => m.state (prefixAt n i)
  have unique : ((List.range (2 ^ n)).map code).Nodup := by
    apply map_unique _ _ List.nodup_range
    · intro i hi j hj eq
      apply distinguish (List.mem_range.mp hi) (List.mem_range.mp hj)
      intro k hk
      rw [← meets i (List.mem_range.mp hi) k hk,← meets j (List.mem_range.mp hj) k hk]
      exact congrArg (fun s => m.emit s k) eq
  have inside : (List.range (2 ^ n)).map code ⊆ m.names := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact m.in_names _
  simpa using unique.length_le_of_subset inside

theorem no_bound : ¬ Cover duplicate := by
  intro finite
  obtain ⟨m,h⟩ := (characterization _).mpr finite
  exact Nat.not_lt_of_le (required m.names.length m (fun _ _ _ _ => h _ _)) Nat.lt_two_pow_self

-- A generic interchange law is cheap to lift to arbitrary schedules.
-- Include the accumulated observations in S when their order is visible.
theorem reorder {S E : Type} (f : S → E → S)
    (diamond : ∀ s a b, f (f s a) b = f (f s b) a)
    {xs ys : List E} (perm : xs.Perm ys) (s : S) : xs.foldl f s = ys.foldl f s := by
  induction perm generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b _ => simp only [List.foldl_cons, diamond s b a]
  | trans _ _ left right => exact (left s).trans (right s)

def mark (done : Nat → Bool) (a : Nat) : Nat → Bool := fun k => k == a || done k
theorem marks_commute (done : Nat → Bool) (a b : Nat) :
    mark (mark done a) b = mark (mark done b) a := by
  funext k
  simp [mark,Bool.or_left_comm]

-- Two different subprocesses agree on the completion set. The ordered
-- payment requests, and which one received the last place, still differ.
def dispatch (s : Nat × List Nat) (child : Nat) : Nat × List Nat :=
  (s.1 + 1, s.2 ++ [child])
def allocate (s : Option Nat) (child : Nat) := s.orElse fun _ => some child

theorem order_matters :
    [1,2].foldl mark (fun _ => false) = [2,1].foldl mark (fun _ => false) ∧
    [1,2].foldl dispatch (0,[]) ≠ [2,1].foldl dispatch (0,[]) ∧
    [1,2].foldl allocate none ≠ [2,1].foldl allocate none :=
  ⟨reorder mark marks_commute (.swap _ _ _) _, by decide, by decide⟩

#print axioms required
#print axioms no_bound
#print axioms reorder
#print axioms order_matters
end Parallel
