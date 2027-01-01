import Fox.Decision.Language

namespace Fox.Check

theorem ensured {n : Node} {ok : Bool} {msg : String} {u} (h : ensure n ok msg = .ok u) : ok := by
  cases ok <;> simp [ensure] at *

theorem bind_ok {α β} {x : Check α} {f : α → Check β} {y}
    (ok : (x >>= f) = .ok y) : ∃ t, x = .ok t ∧ f t = .ok y := by
  cases x with
  | error => contradiction
  | ok t => exact ⟨t,rfl,ok⟩

theorem traversed {α β} {f : α → Check β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    (∀ x ∈ xs, ∃ y, f x = .ok y) ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y) := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = _ at ok
    cases ok
    simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases ha : f a <;> cases ht : xs.mapM f <;>
      simp [ha,ht,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
    subst ys
    obtain ⟨total,exactly⟩ := ih ht
    simp only [List.mem_cons,exactly]
    grind

end Fox.Check
