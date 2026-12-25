import Fox.Flow.Zone.Independence

/- A permutation maps a representative's columns to concrete case indices.
   It fixes every case mentioned by an assertion. Outside the population
   it is the identity so that total clock valuations agree there too. -/
namespace Fox.Flow.Zone.Orbit

structure Renaming (pins : List Nat) (p q : Population) (f : Nat → Nat) : Prop where
  size : q.size = p.size
  perm : ((List.range q.size).map f).Perm (List.range p.size)
  fixed : ∀ i ∈ pins, f i = i
  outside : ∀ i, ¬i < q.size → f i = i
  slots : ∀ i, q[i]! = p[f i]!

variable {pins : List Nat} {p q r : Population} {f g : Nat → Nat} {i j : Nat}

theorem Renaming.identity (pins : List Nat) (p : Population) : Renaming pins p p id :=
  ⟨rfl,by simp,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem Renaming.comp (a : Renaming pins p q f) (b : Renaming pins q r g) :
    Renaming pins p r (f ∘ g) where
  size := b.size.trans a.size
  perm := by simpa only [List.map_map] using (b.perm.map f).trans a.perm
  fixed := fun k h => by simp [a.fixed k h,b.fixed k h]
  outside := fun k hk => by simp [b.outside k hk,a.outside k (by rwa [← b.size])]
  slots := fun k => (b.slots k).trans (a.slots (g k))

theorem Renaming.lt (a : Renaming pins p q f) (hi : i < q.size) : f i < p.size :=
  List.mem_range.mp (a.perm.mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr hi)))

theorem Renaming.onto (a : Renaming pins p q f) (hi : i < p.size) :
    ∃ j < q.size, f j = i := by
  simpa only [List.mem_map,List.mem_range] using a.perm.mem_iff.mpr (List.mem_range.mpr hi)

theorem Renaming.inj (a : Renaming pins p q f) (hi : i < q.size) (hj : j < q.size)
    (eq : f i = f j) : i = j := by
  have nodup := a.perm.symm.nodup List.nodup_range
  have diff := List.pairwise_iff_getElem.mp nodup
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have := diff i j (by simpa) (by simpa) lt
    simp [eq] at this
  · exact same
  · have := diff j i (by simpa) (by simpa) gt
    simp [eq] at this

private theorem indices (p : Population) :
    (List.range p.size).map (fun i => p[i]!) = p.toList := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp [getElem!_pos p i (by simpa using hi)]

theorem Renaming.records (a : Renaming pins p q f) : q.toList.Perm p.toList := by
  rw [← indices q,← indices p]
  have change := a.perm.map (fun i => p[i]!)
  rw [List.map_map] at change
  simpa only [a.slots,Function.comp_def] using change

theorem Renaming.update (a : Renaming pins p q f) (hi : i < q.size) (c : Case) :
    Renaming pins (p.set! (f i) c) (q.set! i c) f where
  size := by simpa [Array.set!_eq_setIfInBounds] using a.size
  perm := by simpa [Array.set!_eq_setIfInBounds] using a.perm
  fixed := a.fixed
  outside := by simpa [Array.set!_eq_setIfInBounds] using a.outside
  slots := by
    intro k
    by_cases hk : k < q.size
    · rw [Independent.set_get c hk,Independent.set_get c (a.lt hk),a.slots]
      simp only [show f i = f k ↔ i = k from ⟨a.inj hi hk,congrArg f⟩]
    · have h : ¬ f k < p.size := by
        -- The source map is the identity outside the population.
        rw [a.outside k hk,← a.size]
        exact hk
      rw [getElem!_neg _ _ (by simpa [Array.set!_eq_setIfInBounds] using hk),
          getElem!_neg _ _ (by simpa [Array.set!_eq_setIfInBounds] using h)]

def sorted (pins : List Nat) (p : Population) := reorder (orderFor (some pins) (flat p)) p

theorem sorting (pins : List Nat) (p : Population) :
    Renaming pins p (sorted pins p) (source (orderFor (some pins) (flat p))) := by
  unfold sorted orderFor
  dsimp only
  split
  · rename_i check
    let o := arrange pins (flat p)
    have perm : o.toList.Perm (List.range p.size) := by
      simpa only [flat_size] using List.isPerm_iff.mp (Bool.and_eq_true_iff.mp check).1
    have size : o.size = p.size := by simpa using perm.length_eq
    change Renaming pins p (reorder o p) (source o)
    rw [reorder]
    split
    · rename_i empty
      rw [Array.isEmpty_iff.mp empty,source_empty]
      exact Renaming.identity ..
    refine ⟨by simp [size],?_,?_,?_,?_⟩
    · rw [Array.size_map,show (List.range o.size).map (source o) = o.toList from ?_]
      · exact perm
      apply List.ext_getElem
      · simp
      intro i hi _
      simp [source,show i < o.size by simpa using hi]
    · simpa only [List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp check).2
    · intro k hk
      simp only [Array.size_map] at hk
      simp [source,Array.getElem?_eq_none (Nat.le_of_not_gt hk)]
    · intro k
      by_cases hk : k < o.size
      · simp [source,hk]
      · rw [getElem!_neg _ _ (by simpa using hk)]
        rw [show source o k = k by simp [source,Array.getElem?_eq_none (Nat.le_of_not_gt hk)]]
        exact (getElem!_neg p k (by rwa [← size])).symm
  · rw [source_empty]
    exact Renaming.identity ..

theorem flat_sorted (pins : List Nat) (p : Population) :
    flat (sorted pins p) = canonical (some pins) (flat p) := by
  unfold sorted canonical reorder
  split
  · rfl
  · simp [flat,Array.map_map,Function.comp_def,← flat_get]

theorem ages_sorted (pins : List Nat) (p : Population) :
    System.ages (sorted pins p) = System.ages p ∘ source (orderFor (some pins) (flat p)) := by
  funext i
  exact congrArg age ((sorting pins p).slots i)

theorem Renaming.stripped (a : Renaming pins p q f) :
    Renaming pins (flat p) (flat q) f where
  size := by simpa using a.size
  perm := by simpa using a.perm
  fixed := a.fixed
  outside := by simpa using a.outside
  slots := by simp [a.slots]

private theorem sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih il => exact ih.trans il

theorem Renaming.capacity (a : Renaming pins p q f) (m : Model) :
    allowed m q = allowed m p := by
  unfold allowed
  congr 1
  funext item
  obtain ⟨_,_,members⟩ := item
  dsimp only
  rw [sum_eq (a.records.map (fun c => c.countP fun (k,s) => members.contains (k,s.state.tag)))]

theorem Renaming.choose (a : Renaming pins p q f) (m : Model) (hi : i < q.size) (e : Delivery) :
    decision m q i e = decision m p (f i) e := by
  have eq : admitted m q i e = admitted m p (f i) e := by
    funext b
    unfold admitted
    rw [(a.update hi _).capacity]
  simp only [decision,a.slots,eq]

end Fox.Flow.Zone.Orbit
