import Fox.Flow.Zone.Reach

/- A trace can keep any subset of the cases. A target position outside
   the selection stays fresh. This also lets us replay a small witness
   at its original, possibly sparse, indices in a larger population. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {xs ys : List Nat} {m : Model} {p q : Population} {i k n : Nat} {f : Nat → Nat}

def load (members : List Endpoint) (c : Case) :=
  c.countP fun (a,s) => members.contains (a,s.state.tag)

def idle (m : Model) := m.capacities.all fun (_,_,members) => load members (fresh m) == 0

def usage (p : Population) (members : List Endpoint) (i : Nat) := load members p[i]!

theorem allowed_iff :
    allowed m p ↔ ∀ item ∈ m.capacities,
      ((List.range p.size).map (usage p item.2.2)).sum ≤ item.2.1 := by
  have eq : p.toList = (List.range p.size).map (fun i => p[i]!) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    simp [getElem!_pos p i (by simpa using hi)]
  simp only [allowed,eq,List.map_map,Function.comp_def,List.all_eq_true,decide_eq_true_eq]
  rfl

theorem split_sum (w : Nat → Nat) (hi : i ∈ xs) :
    (xs.map w).sum = w i + ((xs.erase i).map w).sum := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases h : j = i
    · simp [h]
    rw [List.erase_cons_tail (by simpa using h)]
    simp only [List.map_cons,List.sum_cons,ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]
    omega

-- Deleting indices cannot increase resource use. If all omitted
-- contributions vanish, the selected sum is the entire sum.
theorem selected_sum (w : Nat → Nat) (hx : xs.Nodup) (hy : ys.Nodup) (sub : xs ⊆ ys) :
    (xs.map w).sum ≤ (ys.map w).sum ∧
    ((∀ j ∈ ys, j ∉ xs → w j = 0) → (xs.map w).sum = (ys.map w).sum) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.zero_le,true_and]
    intro zero
    exact (List.sum_eq_zero_iff_forall_eq_nat.mpr (by
      rintro _ h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact zero j hj (by simp))).symm
  | cons i xs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp hx
    have mem : i ∈ ys := sub List.mem_cons_self
    have rest : xs ⊆ ys.erase i := by
      intro j hj
      exact hy.mem_erase_iff.mpr ⟨by rintro rfl; contradiction, sub (List.mem_cons_of_mem _ hj)⟩
    obtain ⟨le,eq⟩ := ih uniq (hy.erase i) rest
    rw [split_sum w mem,List.map_cons,List.sum_cons]
    refine ⟨by omega,fun zero => congrArg (w i + ·) (eq ?_)⟩
    intro j hj out
    obtain ⟨ne,inY⟩ := hy.mem_erase_iff.mp hj
    exact zero j inY (by simp [ne,out])

theorem lookup (h : i ∈ xs) : xs[xs.idxOf i]! = i := by
  have found : ∃ y ∈ xs, y == i := ⟨i,h,by simp⟩
  rw [getElem!_pos xs _ (List.idxOf_lt_length_of_mem h)]
  exact beq_iff_eq.mp (List.findIdx_getElem (p := fun y => y == i) (xs := xs)
    (w := List.findIdx_lt_length_of_exists found))

theorem distinct (h : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨no,uniq⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.nodup_cons,List.mem_map]
    refine ⟨?_,ih uniq (fun j hj k hk => inj j (by simp [hj]) k (by simp [hk]))⟩
    rintro ⟨j,hj,eq⟩
    exact no ((inj j (by simp [hj]) i (by simp) eq) ▸ hj)

structure Selection (n k : Nat) (xs : List Nat) (f : Nat → Nat) : Prop where
  unique : xs.Nodup
  src : ∀ i ∈ xs, i < n
  dst : ∀ i ∈ xs, f i < k
  inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j

theorem compact (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k) :
    Selection n k xs (fun i => xs.idxOf i) where
  unique := h
  src := bounds
  dst := fun _ hi => Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hi) fits
  inj := by
    intro i hi j hj eq
    exact (lookup hi).symm.trans ((congrArg (fun t => xs[t]!) eq).trans (lookup hj))

theorem expand (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k) :
    Selection k n (xs.map (fun i => xs.idxOf i)) (fun j => xs[j]!) := by
  have s := compact h bounds fits
  refine ⟨distinct h s.inj,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact s.dst _ hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rw [lookup hi]; exact bounds _ hi
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [lookup hi,lookup hj] at eq
    rw [eq]

def Neutral (m : Model) (c : Case) :=
  firstDue m c = none ∧ ∀ item ∈ m.capacities, load item.2.2 c = 0

theorem neutral_fresh (free : idle m) : Neutral m (fresh m) :=
  ⟨fresh_ready _,fun item mem => beq_iff_eq.mp (List.all_eq_true.mp free item mem)⟩

structure View (m : Model) (xs : List Nat) (f : Nat → Nat) (p q : Population) : Prop where
  sel : Selection p.size q.size xs f
  same : ∀ i ∈ xs, q[f i]! = p[i]!
  other : ∀ j < q.size, j ∉ xs.map f → Neutral m q[j]!

theorem View.update (v : View m xs f p q) (hi : i ∈ xs) (c : Case) :
    View m xs f (p.set! i c) (q.set! (f i) c) := by
  refine ⟨by simpa using v.sel,?_,?_⟩
  · intro j hj
    rw [set_get _ (v.sel.dst _ hj),set_get _ (v.sel.src _ hj),v.same j hj]
    simp only [show f i = f j ↔ i = j from ⟨v.sel.inj i hi j hj,congrArg f⟩]
  · intro j hj out
    have lt : j < q.size := by simpa using hj
    have ne : f i ≠ j := by rintro rfl; exact out (List.mem_map_of_mem hi)
    rw [set_get _ lt,ite_eq_right ne]
    exact v.other j lt out

theorem View.usage_eq (v : View m xs f p q) {item} (mem : item ∈ m.capacities) :
    ((List.range q.size).map (usage q item.2.2)).sum = (xs.map (usage p item.2.2)).sum := by
  have sub : xs.map f ⊆ List.range q.size := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (v.sel.dst i hi)
  have he := (selected_sum (usage q item.2.2) (distinct v.sel.unique v.sel.inj)
    List.nodup_range sub).2 (fun j hj out => (v.other j (List.mem_range.mp hj) out).2 item mem)
  rw [← he,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i hi => by simp [usage,v.same i hi]))

theorem View.admissible (v : View m xs f p q) (ok : allowed m p) :
    allowed m q := by
  apply allowed_iff.mpr
  intro item mem
  rw [v.usage_eq mem]
  have sub : xs ⊆ List.range p.size := fun i hi => List.mem_range.mpr (v.sel.src i hi)
  exact Nat.le_trans (selected_sum _ v.sel.unique List.nodup_range sub).1 (allowed_iff.mp ok item mem)

end Fox.Flow.Zone.Cutoff
