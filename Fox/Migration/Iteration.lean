import Fox.Migration.Paths
import Fox.Equivalence.Affine

/- One joint rule is selected for all iterations. The count is symbolic.
   Quantifier-free endpoint tests are a filter only. Check the full
   interval on a concrete model and refine from both ends on failure. -/
namespace Fox.Migration.Iteration
open Expr Fox.Equivalence

def count := var "loop_count"
def index := var "loop_index"

def instanceAt (g i : Expr) := g.subst [("loop_index",i)]

def valid (g : Expr) (ρ : Assignment) (i : Nat) :=
  g.holds (("loop_index",(i : Int)) :: ρ)

def firstBad (g : Expr) (ρ : Assignment) (n : Nat) :=
  (List.range n).find? fun i => !(valid g ρ i)

theorem checked_iff (g ρ n) :
    firstBad g ρ n = none ↔ ∀ i < n, valid g ρ i = true := by
  simp [firstBad,List.find?_eq_none,List.mem_range]

theorem instance_iff {g x ρ} {i : Nat} (h : x.val ρ = (i : Int)) :
    (instanceAt g x).Holds ρ ↔ valid g ρ i = true := by
  simp [instanceAt,Holds,subst_preserves_semantics,h,valid,holds]

private def requireAt (g : Expr) (offset : Nat) (i : Expr) :=
  disj (op (.cmp .le) count (num offset)) (instanceAt g i)

-- If the failure was at j and the run had n steps, then d = n-1-j.
-- A shorter run need not visit either position.
def cut (g : Expr) (j d : Nat) :=
  conj (requireAt g j (.num j)) (requireAt g d (op .sub count (num (d+1))))

private theorem required (g ρ offset i) :
    (requireAt g offset i).Holds ρ ↔
      count.val ρ ≤ (offset : Int) ∨ (instanceAt g i).Holds ρ := by
  rw [requireAt,disj_holds]
  by_cases h : count.val ρ ≤ (offset : Int) <;> simp [Holds,val,h]

theorem cut_valid {g ρ n} (size : count.val ρ = (n : Nat))
    (ok : firstBad g ρ n = none) (j d : Nat) : (cut g j d).Holds ρ := by
  rw [cut,conj_holds,required,required,size]
  have all := (checked_iff ..).mp ok
  constructor
  · by_cases h : j < n
    · exact .inr ((instance_iff (i := j) rfl).mpr (all j h))
    · exact .inl (by omega)
  · by_cases h : d < n
    · right
      apply (instance_iff (i := n-1-d) ?_).mpr (all _ (by omega))
      simp only [val,size]
      omega
    · exact .inl (by omega)

theorem cut_excludes {g ρ n j} (size : count.val ρ = (n : Nat))
    (bad : firstBad g ρ n = some j) (d : Nat) : ¬ (cut g j d).Holds ρ := by
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some bad)
  have missed : (!valid g ρ j) = true := List.find?_some (p := fun i => !(valid g ρ i)) bad
  rw [cut,conj_holds,required,size,instance_iff (i := j) rfl]
  rintro ⟨le | hit,_⟩
  · omega
  · simp [hit] at missed

-- Check the update of each field against a translation on all inputs.
def shift (key : String) (term : Expr) : Option Int :=
  let d := term.val []
  if Affine.equal term (op .add (var ("state_" ++ key)) (num d)) then some d else none

theorem shift_step {key x d} (h : shift key x = some d) (ρ : Assignment)
    (start i : Int) (atIndex : (var ("state_" ++ key)).val ρ = start + i*d) :
    x.val ρ = start + (i+1)*d := by
  simp only [shift] at h
  split at h
  · rename_i eq
    cases h
    rw [Affine.sound eq ρ]
    simp only [val] at atIndex ⊢
    rw [atIndex,Int.add_mul,Int.one_mul,Int.add_assoc]
  · contradiction

end Fox.Migration.Iteration
