import Fox.Flow.Zone.Blockers
import Fox.Flow.Zone.Completion
import Fox.Flow.Zone.Next

/- A continuation can depend on cases missing from the formula.
   Keep every current holder, plus one case for the scheduler. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n k i : Nat} {xs ys : List Nat}

def capacitySum (m : Model) := (m.capacities.map (·.2.1)).sum

theorem capacity_bound (m : Model) (r : Nat) : Covers m (r + capacitySum m + 1) := by
  refine ⟨by omega, fun _ item mem => ?_⟩
  have h : item.2.1 ≤ capacitySum m := by
    unfold capacitySum
    revert mem
    induction m.capacities with
    | nil => simp
    | cons a rest ih =>
      intro mem
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|h
      · omega
      exact Nat.le_add_left_of_le (ih h)
  omega

private theorem combine (hx : xs.Nodup) (hy : ys.Nodup) :
    ∃ zs : List Nat, zs.Nodup ∧ zs.length ≤ xs.length + ys.length ∧
      (∀ j, j ∈ zs ↔ j ∈ xs ∨ j ∈ ys) ∧ (∀ j ∈ xs, zs.idxOf j = xs.idxOf j) := by
  let rest := ys.filter fun j => j ∉ xs
  refine ⟨xs ++ rest,List.nodup_append.mpr ⟨hx,hy.sublist List.filter_sublist,?_⟩,
    by rw [List.length_append]; exact Nat.add_le_add_left (List.length_filter_le ..) _,?_,?_⟩
  · intro j hj l hl e
    subst l
    simp [rest,hj] at hl
  · intro j
    by_cases h : j ∈ xs <;> simp [rest,h]
  · intro j h
    simp [List.idxOf_append,h]

theorem holders (ok : allowed m p) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length ≤ capacitySum m ∧ (∀ i ∈ xs, i < p.size) ∧
      ∀ i < p.size, i ∉ xs → ∀ item ∈ m.capacities, usage p item.2.2 i = 0 := by
  have all := allowed_iff.mp ok
  unfold capacitySum
  revert all
  induction m.capacities with
  | nil => exact fun _ => ⟨[],by simp⟩
  | cons item rest ih =>
    intro all
    obtain ⟨xs,hx,small,src,zero⟩ := ih (fun a ha => all a (List.mem_cons_of_mem _ ha))
    let w := usage p item.2.2
    let ys := (List.range p.size).filter (fun j => w j != 0)
    have mem : ∀ j, j ∈ ys ↔ j < p.size ∧ w j ≠ 0 := by simp [ys]
    have hy : ys.Nodup := List.nodup_range.sublist List.filter_sublist
    have le := Nat.le_trans (length_le w (xs := ys) (fun j hj => ((mem j).mp hj).2))
      (Nat.le_trans (selected_sum w hy List.nodup_range List.filter_sublist.subset).1
        (all item List.mem_cons_self))
    obtain ⟨zs,uniq,sz,part,_⟩ := combine hx hy
    refine ⟨zs,uniq,by simp only [List.map_cons,List.sum_cons]; omega,?_,?_⟩
    · intro j h
      exact ((part j).mp h).elim (src j) (fun hj => ((mem j).mp hj).1)
    intro j hj out a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact Classical.byContradiction fun ne => out ((part j).mpr (.inr ((mem j).mpr ⟨hj,ne⟩)))
    exact zero j hj (fun h => out ((part j).mpr (.inl h))) a h

-- The first slots keep the order of the names in the assertion.
structure Support (m : Model) (p : Population) (xs ys : List Nat) (k : Nat) : Prop where
  uniq : ys.Nodup
  src : ∀ i ∈ ys, i < p.size
  fits : ys.length ≤ k
  keep : ∀ i ∈ xs, i ∈ ys ∧ ys.idxOf i = xs.idxOf i
  omitted : ∀ i < p.size, i ∉ ys → Neutral m p[i]!

theorem select (ok : allowed m p) (h : xs.Nodup) (bounds : ∀ j ∈ xs, j < p.size)
    (room : xs.length + capacitySum m + 1 ≤ k)
    (hi : i < p.size) (clear : ClearExcept m p i) :
    ∃ ys, Support m p xs ys k ∧ i ∈ ys := by
  obtain ⟨hs,unique,sz,src,zero⟩ := holders ok
  obtain ⟨zs,hz,s1,mem1,keep1⟩ := combine h unique
  obtain ⟨ys,hy,s2,mem2,keep2⟩ := combine hz (show [i].Nodup by simp)
  have part (j) : j ∈ ys ↔ (j ∈ xs ∨ j ∈ hs) ∨ j = i := by simp [mem2,mem1]
  refine ⟨ys,⟨hy,?_,by simp only [List.length_singleton] at s2; omega,?_,?_⟩,
    (part i).mpr (.inr rfl)⟩
  · intro j hj
    rcases (part j).mp hj with (a|a)|rfl
    · exact bounds _ a
    · exact src _ a
    · exact hi
  · intro j hj
    exact ⟨(part j).mpr (.inl (.inl hj)),(keep2 j ((mem1 j).mpr (.inl hj))).trans (keep1 j hj)⟩
  · intro j hj out
    rw [part] at out
    exact ⟨clear j hj (fun e => out (.inr e)),zero j hj (fun a => out (.inl (.inr a)))⟩

theorem Support.pair (free : idle m) (hp : Host.Reachable m n p)
    (s : Support m p xs ys k) :
    ∃ q, Host.Reachable m k q ∧ View m ys ys.idxOf p q ∧
      View m (ys.map ys.idxOf) (fun j => ys[j]!) q p := by
  obtain ⟨q,hq,v⟩ := project free (compact s.uniq (n := n)
    (by rw [← (invariant free hp).1]; exact s.src) s.fits) hp
  refine ⟨q,hq,v,by rw [(invariant free hq).1]; exact expand s.uniq s.src s.fits,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rw [lookup hi,v.same _ hi]
  · intro j hj out
    refine s.omitted _ hj (fun h => out ?_)
    exact List.mem_map.mpr ⟨_,List.mem_map_of_mem h,lookup h⟩

variable {f : Nat → Nat}

theorem extendList (sel : Selection n k xs f) (room : xs.length + ys.length ≤ k)
    (bounds : ∀ i ∈ ys, i < n) :
    ∃ zs g, Selection n k zs g ∧ ys ⊆ zs ∧ (∀ j ∈ xs, j ∈ zs ∧ g j = f j) ∧
      zs.length ≤ xs.length + ys.length := by
  induction ys generalizing xs f with
  | nil => exact ⟨_,_,sel,by simp,(fun _ h => ⟨h,rfl⟩),by simp⟩
  | cons i ys ih =>
    simp only [List.length_cons] at room
    obtain ⟨zs,g,larger,mem,same,len⟩ := extend sel (by omega) (bounds i List.mem_cons_self)
    obtain ⟨ws,u,wide,sub,agree,sz⟩ := ih larger (by omega) (fun _ h => bounds _ (List.mem_cons_of_mem _ h))
    refine ⟨ws,u,wide,List.cons_subset.mpr ⟨(agree _ mem).1,sub⟩,?_,by rw [List.length_cons]; omega⟩
    intro j hj
    obtain ⟨inZ,hg⟩ := same j hj
    exact ⟨(agree j inZ).1,(agree j inZ).2.trans hg⟩

theorem Selection.back (sel : Selection n k xs f) :
    ∃ g, Selection k n (xs.map f) g ∧ ∀ i ∈ xs, g (f i) = i := by
  let g (j : Nat) := xs[(xs.map f).idxOf j]!
  have inv (i : Nat) (hi : i ∈ xs) : g (f i) = i := by
    have mem : f i ∈ xs.map f := List.mem_map_of_mem hi
    have lt := List.idxOf_lt_length_of_mem mem
    have h : (xs.map f).idxOf (f i) < xs.length := by simpa using lt
    apply sel.inj _ (by rw [show g (f i) = _ from getElem!_pos xs _ h]; exact List.getElem_mem _) i hi
    have e := lookup mem
    rwa [getElem!_pos (xs.map f) _ lt,List.getElem_map,← getElem!_pos xs _ h] at e
  refine ⟨g,⟨distinct sel.unique sel.inj,?_,?_,?_⟩,inv⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact sel.dst _ hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rw [inv _ hi]; exact sel.src _ hi
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [inv i hi,inv j hj] at eq
    rw [eq]

theorem paired (free : idle m) (hp : Host.Reachable m n p) (sel : Selection n k xs f)
    (room : xs.length + capacitySum m + 1 ≤ k) (pos : 0 < n) :
    ∃ q ys g u, Related m n k ys g p q ∧ Related m k n (ys.map g) u q p ∧
      ∀ j ∈ xs, j ∈ ys ∧ g j = f j ∧ u (g j) = j := by
  obtain ⟨size,ok⟩ := invariant free hp
  have pivot : ∃ i < p.size, ClearExcept m p i := by
    cases h : Host.lock m p with
    | none => exact ⟨0,by omega,fun j hj _ => (unlocked ..).mp h _ hj⟩
    | some i =>
      have hi := ((locked ..).mp h).1
      exact ⟨i,hi,(gate hi (one_due hp)).mp (.inr h)⟩
  obtain ⟨i,hi,clear⟩ := pivot
  obtain ⟨bs,s,_⟩ := select ok (xs := []) (k := capacitySum m + 1) (by simp) (by simp) (by simp) hi clear
  obtain ⟨ys,g,sel',sub,agree,_⟩ := extendList (ys := bs) sel (by have := s.fits; omega)
    (by rw [← size]; exact s.src)
  obtain ⟨q,hq,v⟩ := project free sel' hp
  obtain ⟨u,rev,inv⟩ := sel'.back
  refine ⟨q,ys,g,u,⟨hp,hq,v⟩,⟨hq,hp,by rw [size,(invariant free hq).1]; exact rev,?_,?_⟩,
    fun j hj => ⟨(agree j hj).1,(agree j hj).2,inv j (agree j hj).1⟩⟩
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    rw [inv _ hl,v.same _ hl]
  · intro j hj out
    exact s.omitted _ hj (fun h => out (List.mem_map.mpr ⟨_,List.mem_map_of_mem (sub h),inv j (sub h)⟩))

end Fox.Flow.Zone.Cutoff
