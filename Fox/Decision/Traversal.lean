import Fox.Decision.Language

namespace Fox.Check

-- Read an invariant about successful check results using Lean's list
-- loop rule. Both early termination and ordinary iteration preserve it.
open Std.WP in
theorem loop {α β : Type} {xs : List α} {s t : β} {f : α → β → Check (ForInStep β)}
    (inv : β → Prop) (init : inv s) (ok : forIn xs s f = .ok t)
    (step : ∀ a b r, inv b → f a b = .ok r → inv r.value) : inv t := by
  have h := Spec.forIn_list_const_inv (xs := xs) (init := s) (f := f)
    (inv := inv) (eposts := fun _ => True) (by
      intro a b
      constructor
      intro hb
      rw [Except.wp_apply_eq]
      cases he : f a b with
      | error => trivial
      | ok r => cases r <;> exact step _ _ _ hb he)
  rw [ok] at h
  exact h.le_wp init

theorem ensured {n : Node} {ok : Bool} {msg : String} {u} (h : ensure n ok msg = .ok u) : ok := by
  cases ok <;> simp [ensure] at *

theorem bind_ok {α β} {x : Check α} {f : α → Check β} {y}
    (ok : (x >>= f) = .ok y) : ∃ t, x = .ok t ∧ f t = .ok y := by
  cases x with
  | error => contradiction
  | ok t => exact ⟨t,rfl,ok⟩

theorem inserted {α} {n : Node} {xs ys : Table α} {k v}
    (ok : insert n xs k v = .ok ys) : ys = xs ++ [(k,v)] := by
  unfold insert at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  rfl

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

theorem Fox.Table.mem_of_lookup {α} {xs : Fox.Table α} {k v} (h : xs.lookup k = some v) :
    (k,v) ∈ xs := by
  obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp h
  rw [parts]
  simp

theorem Fox.Table.lookup_of_mem {α} {xs : Fox.Table α} {k v} (h : (k,v) ∈ xs)
    (unique : (xs.map Prod.fst).Nodup) : xs.lookup k = some v := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp h
  rw [List.map_append] at unique
  exact List.lookup_eq_some_iff.mpr ⟨_,_,rfl,fun x mem => bne_iff_ne.mpr
    ((List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem) k (by simp)).symm⟩
