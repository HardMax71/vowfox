import Fox.Decision.Denotation

open Fox Fox.Core
namespace NativeComparison

-- The comparison arm executes the guard proposition directly.
def run (ρ : Assignment) : Guard → Bool
  | .truth b => b
  | .compare op x y => decide (op.denote (x.denote ρ) (y.denote ρ))
  | .both p q => run ρ p && run ρ q
  | .either p q => run ρ p || run ρ q
  | .neg p => !run ρ p

theorem agrees (ρ : Assignment) (g : Guard) : run ρ g = g.compile.holds ρ := by
  apply Bool.eq_iff_iff.mpr
  rw [Expr.holds_iff, Guard.correct]
  induction g <;> simp_all [run, Guard.denote, -Comparison.denote, ← Bool.not_eq_true]

-- Lean also supports inspecting a three-way comparison. This second
-- implementation measures what is gained if the ordering is already known.
def inspect : Comparison → Ordering → Bool
  | .eq => Ordering.isEq | .ne => Ordering.isNe
  | .lt => Ordering.isLT | .le => Ordering.isLE
  | .gt => Ordering.isGT | .ge => Ordering.isGE

theorem byOrder (a b : Int) (op : Comparison) :
    inspect op (compare a b) = decide (op.denote a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  cases op <;> simp [inspect, Comparison.denote, Ordering.isEq_eq_beq_eq,
    Ordering.isNe_eq_not_beq_eq, Ordering.isLT_eq_beq_lt, Ordering.isGT_eq_beq_gt,
    Int.compare_eq_lt, Int.compare_eq_gt, Int.isLE_compare,
    Int.isGE_compare, ← Bool.not_eq_true]

#guard run [] (.compare .le (.literal (-3)) (.literal (-3)))
#guard !run [] (.compare .lt (.literal (-3)) (.literal (-3)))
#guard run [] (.compare .ne (.literal 0) (.literal (-1)))

#print axioms agrees
#print axioms byOrder
end NativeComparison
