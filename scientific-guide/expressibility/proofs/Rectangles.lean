import Std

/- Positive rule covers for a two-field threshold. Each accepting rule
   factors into an arbitrary predicate on each individual input field. -/
namespace Rectangles
def eligible (l n e b : Nat) := e ≤ l ∨ (e ≤ l+n ∧ 100*e ≤ b)
def inside (m e b : Nat) := 0 < e ∧ e ≤ m ∧ b ≤ m

def Cover (m l n k : Nat) :=
  ∃ (left right : Fin k → Nat → Prop), ∀ e b, inside m e b →
    (eligible l n e b ↔ ∃ j, left j e ∧ right j b)

theorem upper (m l n : Nat) : Cover m l n (n+1) := by
  let L : Fin (n+1) → Nat → Prop :=
    fun j e => (j.val = 0 ∧ e ≤ l) ∨ e = l + j.val
  let R : Fin (n+1) → Nat → Prop :=
    fun j b => j.val = 0 ∨ 100*(l+j.val) ≤ b
  refine ⟨L,R,?_⟩
  intro e b _
  constructor
  · rintro (small|⟨mid,ratio⟩)
    · exact ⟨⟨0,by omega⟩,.inl ⟨rfl,small⟩,.inl rfl⟩
    · by_cases h : e ≤ l
      · exact ⟨⟨0,by omega⟩,.inl ⟨rfl,h⟩,.inl rfl⟩
      · refine ⟨⟨e-l,by omega⟩,.inr ?_,.inr ?_⟩ <;> simp only <;> omega
  · rintro ⟨j,a,c⟩
    unfold eligible
    unfold L at a
    unfold R at c
    omega

theorem lower {m l n k : Nat} (positive : 0 < l) (wide : 100*(l+n) ≤ m)
    (ok : Cover m l n k) : n+1 ≤ k := by
  obtain ⟨L,R,covers⟩ := ok
  have within (i j : Nat) (a : i ≤ n) (b : j ≤ n) :
      inside m (l+i) (100*(l+j)) := by unfold inside; omega
  have point (i : Nat) (a : i ≤ n) :
      ∃ t, L t (l+i) ∧ R t (100*(l+i)) :=
    (covers _ _ (within i i a a)).mp (.inr ⟨by omega,Nat.le_refl _⟩)
  let pick : Nat → Fin k := fun i =>
    Classical.choose (point (min i n) (Nat.min_le_right _ _))
  have ok (i : Nat) (a : i ≤ n) :
      L (pick i) (l+i) ∧ R (pick i) (100*(l+i)) := by
    have h := Classical.choose_spec (point (min i n) (Nat.min_le_right _ _))
    simpa [pick,Nat.min_eq_left a] using h
  have distinct : ((List.range (n+1)).map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range] at eq
    have bad := (covers _ _ (within j i (by omega) (by omega))).mpr
      ⟨pick j,(ok j (by omega)).1,eq ▸ (ok i (by omega)).2⟩
    unfold eligible at bad
    omega
  have bound := distinct.length_le_of_subset (l₂ := List.finRange k)
    (fun _ _ => List.mem_finRange _)
  rw [List.length_map,List.length_range,List.length_finRange] at bound
  exact bound

theorem example_cost :
    Cover 6000000 10000 40000 40001 ∧
    (∀ k, Cover 6000000 10000 40000 k → 40001 ≤ k) :=
  ⟨upper _ _ _,fun _ => lower (by decide : 0 < 10000) (by decide)⟩

#print axioms upper
#print axioms lower
#print axioms example_cost
end Rectangles
