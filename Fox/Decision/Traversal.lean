import Fox.Decision.Language

-- Recover the declaration paired with a particular value. The relation
-- need not be injective, even when two values have the same spelling.
theorem Fox.source_of_mem {α β} {R : α → β → Prop} {xs : List α} {ys : List β} {y}
    (pairs : List.Forall₂ R xs ys) (mem : y ∈ ys) : ∃ x ∈ xs, R x y := by
  rw [← List.map_snd_zip pairs.length_eq.ge] at mem
  obtain ⟨⟨x,_⟩,pair,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,(List.of_mem_zip pair).1,List.forall₂_zip pairs pair⟩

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
  have pairs := List.mapM_eq_ok_iff_forall₂.mp ok
  refine ⟨List.exists_mapM_eq_ok_iff.mp ⟨_,ok⟩,fun y => ⟨source_of_mem pairs,?_⟩⟩
  rintro ⟨x,mem,step⟩
  rw [← List.map_fst_zip pairs.length_eq.le] at mem
  obtain ⟨⟨_,z⟩,pair,rfl⟩ := List.mem_map.mp mem
  rw [Except.ok.inj (step.symm.trans (List.forall₂_zip pairs pair))]
  exact (List.of_mem_zip pair).2

end Fox.Check

theorem Fox.Table.mem_of_lookup {α} {xs : Fox.Table α} {k v} (h : xs.lookup k = some v) :
    (k,v) ∈ xs := by
  obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp h
  rw [parts]
  simp

theorem Fox.Table.lookup_of_mem {α} {xs : Fox.Table α} {k v} (h : (k,v) ∈ xs)
    (unique : (xs.map Prod.fst).Nodup) : xs.lookup k = some v := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp h
  rw [List.map_append,List.map_cons] at unique
  exact List.lookup_eq_some_iff.mpr ⟨_,_,rfl,fun x mem => bne_iff_ne.mpr
    ((List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem) k List.mem_cons_self).symm⟩
