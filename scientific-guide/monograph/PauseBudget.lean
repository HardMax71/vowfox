import Std

/- Tick labels begin at 1. A list records the ticks of each pause.
   A tick covered by several pauses still costs only one tick.
   We study the counted clock. A separate earlier-stop rule can only
   shorten the run and must be absent for the sharpness witness. -/
namespace PauseBudget
abbrev Schedule := List (List Nat)

def covered (s : Schedule) (k : Nat) : Nat :=
  ((s.flatten.filter (fun i => 1 ≤ i && i ≤ k)).eraseDups).length

def counted (s : Schedule) (k : Nat) : Nat := k - covered s k

theorem distinct_le (xs : List Nat) : xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | a :: rest =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    apply Nat.succ_le_succ
    exact Nat.le_trans (distinct_le _) (List.length_filter_le _ rest)
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

theorem pause_sum (s : Schedule) (t : Nat)
    (duration : ∀ a ∈ s, a.length ≤ t) :
    s.flatten.length ≤ s.length * t := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    have short := duration a (by simp)
    have tail := ih (fun x hx => duration x (by simp [hx]))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem bound (s : Schedule) (D p t : Nat) (budget : s.length ≤ p)
    (duration : ∀ a ∈ s, a.length ≤ t) :
    D ≤ counted s (D + p*t) := by
  have cap := Nat.le_trans (pause_sum s t duration) (Nat.mul_le_mul_right t budget)
  have lim : covered s (D+p*t) ≤ p*t :=
    Nat.le_trans (distinct_le _) (Nat.le_trans (List.length_filter_le _ _) cap)
  unfold counted
  omega

-- For a clock allowed to run, the bound is reached exactly at the
-- crossing from fewer than D counted ticks to at least D.
theorem crossing (s : Schedule) (D p t : Nat) (positive : 0 < D)
    (budget : s.length ≤ p) (duration : ∀ a ∈ s, a.length ≤ t) :
    (counted s (D+p*t-1) < D ∧ D ≤ counted s (D+p*t)) ↔
      covered s (D+p*t-1) = p*t := by
  have cap := Nat.le_trans (pause_sum s t duration) (Nat.mul_le_mul_right t budget)
  have lim : covered s (D+p*t-1) ≤ p*t :=
    Nat.le_trans (distinct_le _) (Nat.le_trans (List.length_filter_le _ _) cap)
  have h := bound s D p t budget duration
  rw [and_iff_left h]
  unfold counted
  omega

def together : Schedule := [[1],[1]]
def consecutive : Schedule := [[1],[2]]

theorem overlap_control :
    together.length = 2 ∧ together.map List.length = [1,1] ∧
    counted together 1 = 0 ∧ counted together 2 = 1 ∧
    counted consecutive 2 = 0 ∧ counted consecutive 3 = 1 := by decide

#print axioms bound
#print axioms crossing
#print axioms overlap_control
end PauseBudget
