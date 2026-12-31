import Fox.Equivalence.Outputs

/- Compare a pair of inequalities by the signed differences of their
   operands. This works even if the two guards use different axes. -/
namespace Fox.Equivalence.Aligned

private def atom : Expr → Expr → Bool
  | .op a x y, .op b u v =>
    a == b && ["<=", "<", ">", ">=", "==", "!="].contains a &&
      Affine.equal (.op "-" x y) (.op "-" u v)
  | _, _ => false

private theorem atom_sound {p q : Expr} (ok : atom p q) (ρ : Assignment) :
    p.val ρ = q.val ρ := by
  unfold atom at ok
  split at ok
  next a x y b u v =>
    obtain ⟨same,eq⟩ := Bool.and_eq_true_iff.mp ok
    have h := Affine.sound eq ρ
    simp [Expr.val] at h
    simp at same
    obtain ⟨rfl,ops⟩ := same
    rcases ops with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.val] <;> split <;> split <;> omega
  · contradiction

-- Swapping the two endpoint tests of one interval is common under
-- reflection. Keep the recursive comparison linear in the guard tree.
def equal (p q : Expr) : Bool :=
  if p = q then true else
  match p,q with
  | .op a x y, .op b u v =>
    if a = "and" ∧ b = "and" then
      (equal x u && equal y v) || (atom x v && atom y u)
    else if a = "or" ∧ b = "or" then equal x u && equal y v
    else if a = "not" ∧ b = "not" then equal x u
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
  | _ => cases q <;> simp [equal] at ok <;> simp_all

end Fox.Equivalence.Aligned
