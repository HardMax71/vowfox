import Fox.Equivalence.Affine

/- Compare a pair of inequalities by the signed differences of their
   operands. This works even if the two guards use different axes. -/
namespace Fox.Equivalence.Aligned

-- Work over the signed integers used by Expr.val. Strict tests move
-- one unit, including at a negative threshold. Equality admits either sign.
private inductive Test where
  | nonpositive | zero | nonzero
  deriving DecidableEq

private def Test.eval (n : Int) : Test → Int
  | .nonpositive => if n ≤ 0 then 1 else 0
  | .zero => if n = 0 then 1 else 0
  | .nonzero => if n ≠ 0 then 1 else 0

private def normal : Expr → Option (Test × Expr)
  | .op (.cmp .le) x y => some (.nonpositive,.op .sub x y)
  | .op (.cmp .ge) x y => some (.nonpositive,.op .sub y x)
  | .op (.cmp .lt) x y => some (.nonpositive,.op .add (.op .sub x y) (.num 1))
  | .op (.cmp .gt) x y => some (.nonpositive,.op .add (.op .sub y x) (.num 1))
  | .op (.cmp .eq) x y => some (.zero,.op .sub x y)
  | .op (.cmp .ne) x y => some (.nonzero,.op .sub x y)
  | _ => none

private theorem normal_val {e t x} (ok : normal e = some (t,x)) (ρ : Assignment) :
    e.val ρ = t.eval (x.val ρ) := by
  unfold normal at ok
  split at ok <;> cases ok <;> simp only [Expr.val,Test.eval,Core.Comparison.denote] <;>
    apply ite_cond_congr <;> apply propext <;> omega

private def atom (p q : Expr) : Bool :=
  match normal p,normal q with
  | some (a,x),some (b,y) =>
    decide (a = b) && (Affine.equal x y ||
      (decide (a ≠ .nonpositive) && Affine.equal x (.op .sub (.num 0) y)))
  | _,_ => false

private theorem atom_sound {p q : Expr} (ok : atom p q) (ρ : Assignment) :
    p.val ρ = q.val ρ := by
  unfold atom at ok
  split at ok
  next a x b y hp hq =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rw [normal_val hp,normal_val hq]
    obtain ⟨rfl,same | ⟨symm,flip⟩⟩ := ok
    · rw [Affine.sound same ρ]
    · have h := Affine.sound flip ρ
      simp only [Expr.val] at h
      cases a <;> simp [Test.eval] at * <;> split <;> split <;> omega
  · contradiction

-- Swapping the two endpoint tests of one interval is common under
-- reflection. Keep the recursive comparison linear in the guard tree.
def equal (p q : Expr) : Bool :=
  if p = q then true else
  match p,q with
  | .op a x y, .op b u v =>
    if a = .both ∧ b = .both then
      (equal x u && equal y v) || (atom x v && atom y u)
    else if a = .either ∧ b = .either then equal x u && equal y v
    else if a = .neg ∧ b = .neg then equal x u
    else atom p q
  | _,_ => false

theorem sound {p q : Expr} (ok : equal p q) (ρ : Assignment) : p.val ρ = q.val ρ := by
  induction p generalizing q with
  | op a x y hx hy =>
    cases q <;> try solve | simp [equal] at ok
    rw [equal] at ok
    split at ok
    · rename_i h; rw [h]
    split at ok
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      rcases Bool.or_eq_true_iff.mp ok with h | h <;> obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      · simp only [Expr.val,hx l,hy r]
      · simp only [Expr.val,atom_sound l ρ,atom_sound r ρ,Bool.and_comm]
    split at ok
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Expr.val,hx l,hy r]
    split at ok
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      simp only [Expr.val,hx ok]
    exact atom_sound ok ρ
  | _ => cases q <;> simp [equal] at ok
         simp_all

end Fox.Equivalence.Aligned
