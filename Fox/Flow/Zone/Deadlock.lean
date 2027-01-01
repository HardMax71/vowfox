import Fox.Flow.Zone.Continuation
import Fox.Flow.Runtime

/- A deadlocked population cannot be padded with arbitrary fresh cases.
   When there is no scheduler lock, replay a reachable zero-load case in
   each spare slot before replaying the holders. Equal loads and equal
   local records mean that no new move becomes available. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n k i : Nat} {xs : List Nat} {f : Nat → Nat}

private theorem fill (free : idle m) (blocked : List Nat)
    (ht : Host.Reachable m 1 q) (ok : Neutral m q[0]!) (k : Nat) :
    ∃ r, Host.Reachable m k r ∧
      ∀ j < r.size, r[j]! = if j ∈ blocked then fresh m else q[0]! := by
  have aux (l : Nat) (le : l ≤ k) :
      ∃ r, Host.Reachable m k r ∧ ∀ j < r.size,
        r[j]! = if j ∈ blocked ∨ l ≤ j then fresh m else q[0]! := by
    induction l with
    | zero => exact ⟨_,.initial,fun j hj => by simp [initial_get m (show j < k by simpa [initial] using hj)]⟩
    | succ l ih =>
      obtain ⟨r,hr,state⟩ := ih (by omega)
      by_cases skip : l ∈ blocked
      · refine ⟨_,hr,fun j hj => ?_⟩
        rw [state _ hj]
        by_cases e : j = l
        · simp [e,skip]
        simp [show l ≤ j ↔ l+1 ≤ j by omega]
      have hi : l < r.size := by rw [(invariant free hr).1]; omega
      have rest (j) (hj : j < r.size) (_ : j ≠ l) : Neutral m r[j]! := by
        rw [state _ hj]; split
        · exact neutral_fresh free
        exact ok
      refine ⟨_,replay_at free hr hi (by simp [state _ hi]) rest ht,?_⟩
      intro j hj
      have lt : j < r.size := by simpa using hj
      rw [set_get _ lt,state _ lt]
      by_cases e : l = j
      · subst j; simp [skip,Nat.not_succ_le_self]
      simp [e,show l ≤ j ↔ l+1 ≤ j by omega]
  obtain ⟨r,hr,state⟩ := aux k (by omega)
  refine ⟨_,hr,fun j hj => ?_⟩
  have lt : j < k := by rwa [← (invariant free hr).1]
  simp [state j hj, Nat.not_le.mpr lt]

theorem padded (free : idle m) (sel : Selection n k xs f) (hp : Host.Reachable m n p)
    {t : Population} (ht : Host.Reachable m 1 t) (ok : Neutral m t[0]!) :
    ∃ q, Related m n k xs f p q ∧ Outside (xs.map f) (fun _ => t[0]!) q := by
  obtain ⟨r,hr,state⟩ := fill free (xs.map f) ht ok k
  have v : View m xs f (initial m n) r := by
    refine ⟨by rw [(invariant free hr).1]; simpa [initial] using sel,?_,?_⟩
    · intro j hj
      have lt : f j < r.size := by rw [(invariant free hr).1]; exact sel.dst _ hj
      rw [state _ lt,ite_eq_left (List.mem_map_of_mem hj),initial_get m (sel.src _ hj)]
    intro j hj out
    rw [state _ hj,ite_eq_right out]; exact ok
  have rest : Outside (xs.map f) (fun _ => t[0]!) r :=
    fun j hj out => by rw [state _ hj,ite_eq_right out]
  have src : Eventually m (· = p) (initial m n) := until_iff.mpr ⟨_,hp,rfl⟩
  have dest : Eventually m
      (fun q => Related m n k xs f p q ∧ Outside (xs.map f) (fun _ => t[0]!) q) r :=
    (framed (xs := xs) (f := f) (n := n) (k := k) (fun _ => t[0]!)).until
      (fun _ _ _ => id) (fun _ _ h e => e ▸ h) ⟨⟨.initial,hr,v⟩,rest⟩ src
  obtain ⟨w,_,d,h,_⟩ := dest
  exact ⟨w d,h⟩

private theorem spareCase (free : idle m) (hp : Host.Reachable m n p)
    (room : capacitySum m < n) :
    ∃ t, Host.Reachable m 1 t ∧ Neutral m t[0]! ∧
      (Host.lock m p = none → ∃ j < p.size, t[0]! = p[j]!) := by
  by_cases unlockedP : Host.lock m p = none
  · obtain ⟨size,ok⟩ := invariant free hp
    obtain ⟨xs,uniq,sz,_,zero⟩ := holders ok
    have spare : ∃ j < p.size, j ∉ xs := by
      apply Classical.byContradiction
      intro no
      have sub : List.range p.size ⊆ xs :=
        fun j h => Classical.byContradiction fun out => no ⟨j,List.mem_range.mp h,out⟩
      have bound := (selected_sum (fun _ => 1) List.nodup_range uniq sub).1
      simp [List.map_const',List.sum_replicate_nat] at bound
      omega
    obtain ⟨j,hj,out⟩ := spare
    have s : Selection n 1 [j] (fun _ => 0) := by constructor <;> simp <;> omega
    obtain ⟨t,ht,v⟩ := project free s hp
    have same : t[0]! = p[j]! := v.same _ List.mem_cons_self
    refine ⟨t,ht,?_,fun _ => ⟨j,hj,same⟩⟩
    rw [same]
    exact ⟨(unlocked ..).mp unlockedP _ hj,zero _ hj out⟩
  exact ⟨_,.initial,neutral_fresh free,fun h => (unlockedP h).elim⟩

theorem Support.totals (s : Support m p xs ys k) (v : View m ys f p q)
    {item} (mem : item ∈ m.capacities) :
    Host.totalUsage q item.2.2 = Host.totalUsage p item.2.2 := by
  rw [Host.totalUsage,Host.totalUsage,v.usage_eq mem]
  exact (selected_sum _ s.uniq List.nodup_range (fun j hj => List.mem_range.mpr (s.src j hj))).2
    (fun j hj out => (s.omitted j (List.mem_range.mp hj) out).2 item mem)

private theorem copyStep
    (same : ∀ item ∈ m.capacities, Host.totalUsage q item.2.2 = Host.totalUsage p item.2.2)
    (matchCase : ∀ j < q.size, Access m q j → ∃ i < p.size, Access m p i ∧ q[j]! = p[i]!)
    (stuck : Host.Stuck m p) : Host.Stuck m q := by
  rintro ⟨_,step⟩
  obtain ⟨j,c,e,ok,b,hb,safe,good,rfl⟩ := step_iff.mp step
  obtain ⟨hj,gateQ⟩ := access ok
  obtain ⟨i,hi,gateP,eq⟩ := matchCase j hj gateQ
  have solo := ((permission hj).mp ok).2
  rw [eq] at solo
  apply stuck
  refine ⟨_,step_iff.mpr ⟨_,_,_,(permission hi).mpr ⟨gateP,solo⟩,b,hb,safe,?_,rfl⟩⟩
  apply allowed_iff.mpr
  intro item mem
  have h := allowed_iff.mp good item mem
  change Host.totalUsage _ item.2.2 ≤ item.2.1 at h ⊢
  rwa [Host.total_set hj,same _ mem,eq,← Host.total_set hi] at h

def Dead (m : Model) (n : Nat) := Possible m n (fun p => Host.Stuck m p ∧ ¬p.all m.finished)

theorem dead_map (free : idle m) (valid : releases m)
    (room : capacitySum m < n) (space : capacitySum m < k) (bad : Dead m n) : Dead m k := by
  obtain ⟨p,hp,stuck,no⟩ := bad
  obtain ⟨i,hi,neg,clear⟩ := pivot valid hp no
  obtain ⟨t,ht,ok,pick⟩ := spareCase free hp room
  obtain ⟨ys,s,mem⟩ := select (invariant free hp).2 (xs := []) (k := k)
    (by simp) (by simp) (by simpa) hi clear
  have sel := compact s.uniq (n := n) (by rw [← (invariant free hp).1]; exact s.src) s.fits
  obtain ⟨q,⟨_,hq,v⟩,outside⟩ := padded free sel hp ht ok
  refine ⟨q,hq,copyStep (p := p) (fun _ h => s.totals v h) ?_ stuck,?_⟩
  · intro j hj active
    have clean := (gate hj (one_due hq)).mp active
    by_cases named : j ∈ ys.map ys.idxOf
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp named
      refine ⟨l,s.src _ hl,(gate (s.src _ hl) (one_due hp)).mpr ?_,v.same _ hl⟩
      intro a ha ne
      by_cases h : a ∈ ys
      · rw [← v.same _ h]; exact clean _ (v.sel.dst _ h) (fun e => ne (sel.inj _ h _ hl e))
      exact (s.omitted _ ha h).1
    have ready : Host.lock m p = none := by
      apply (unlocked ..).mpr
      intro a ha
      by_cases h : a ∈ ys
      · rw [← v.same _ h]
        exact clean _ (v.sel.dst _ h) (fun e => named (e ▸ List.mem_map_of_mem h))
      exact (s.omitted _ ha h).1
    obtain ⟨l,hl,h⟩ := pick ready
    exact ⟨l,hl,.inl ready,(outside j hj named).trans h⟩
  · intro done
    apply neg
    rw [← v.same _ mem,getElem!_pos q _ (v.sel.dst _ mem)]
    exact Array.all_eq_true.mp done _ _

end Fox.Flow.Zone.Cutoff
