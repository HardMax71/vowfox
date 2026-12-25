import Fox.Flow.Zone.Projection

/- Global completion has a sequential witness. Project any successful
   run to one case, then replay it in each fresh slot. Earlier finishes
   must neither hold a resource nor leave an overdue timer. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {p q : Population} {n i : Nat} {t : Case}

def releases (m : Model) :=
  m.roles.all (fun (_,r) => r.finish.all fun tag => (r.program.timers.lookup tag).isNone) &&
  m.capacities.all fun (_,_,members) =>
    members.all fun (a,tag) => !(m.roles.lookup a).get!.finish.contains tag

theorem neutral_finish (valid : releases m) (done : m.finished t) : Neutral m t := by
  obtain ⟨clocks,limits⟩ := Bool.and_eq_true_iff.mp valid
  have fin := List.all_eq_true.mp done
  constructor
  · apply (due_none ..).mpr
    intro j hj
    have mem := fin t[j]! (by rw [getElem!_pos t j hj]; exact List.getElem_mem hj)
    unfold lag overdue
    change (m.roles.lookup t[j]!.1).get!.finish.contains t[j]!.2.state.tag = true at mem
    dsimp only
    cases e : m.roles.lookup t[j]!.1 with
    | none => exact Nat.sub_self _
    | some r =>
      rw [e] at mem
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp e
      have clear := List.all_eq_true.mp (List.all_eq_true.mp clocks (t[j]!.1,r)
        (by simp [eq])) _ (List.contains_iff_mem.mp mem)
      change t[j]!.2.age - (r.program.timers.lookup t[j]!.2.state.tag).getD t[j]!.2.age = 0
      rw [Option.isNone_iff_eq_none.mp clear]; exact Nat.sub_self _
  · intro item h
    apply List.countP_eq_zero.mpr
    intro x hx held
    have no := List.all_eq_true.mp (List.all_eq_true.mp limits item h) _ (List.contains_iff_mem.mp held)
    have yes := fin x hx
    simp only [yes, Bool.not_true, Bool.false_eq_true] at no

theorem replay_at (free : idle m) (hp : Host.Reachable m n p)
    (hi : i < p.size) (new : p[i]! = fresh m)
    (rest : ∀ j < p.size, j ≠ i → Neutral m p[j]!)
    (hq : Host.Reachable m 1 q) :
    Host.Reachable m n (p.set! i q[0]!) := by
  induction hq with
  | initial =>
    have same : p.set! i (fresh m) = p := by
      apply Array.ext
      · simp
      intro j hj hj'
      rw [← getElem!_pos (p.set! i (fresh m)) j hj,set_get _ hj',← getElem!_pos p j hj']
      split
      · subst j; exact new.symm
      rfl
    exact same.symm ▸ hp
  | @next x y hx step ih =>
    obtain ⟨j,c,e,ok,b,hb,safe,good,rfl⟩ := step_iff.mp step
    have size := (invariant free hx).1
    have lt := (access ok).1
    obtain rfl : j = 0 := by omega
    have v : View m [0] (fun _ => i) x (p.set! i x[0]!) := by
      constructor
      · constructor <;> simp [size,hi]
      · rintro j hj; obtain rfl := List.mem_singleton.mp hj; rw [set_get _ hi,if_pos rfl]
      · intro j hj out
        have h : j < p.size := by simpa using hj
        have ne : j ≠ i := by simpa using out
        rw [set_get _ h,if_neg (Ne.symm ne)]
        exact rest _ h ne
    have allowed' := (v.update List.mem_cons_self _).admissible good
    have run := ih.next (step_iff.mpr ⟨_,_,_,v.permit (one_due hx) (one_due ih) List.mem_cons_self ok,
      b,hb,safe,allowed',rfl⟩)
    rw [set_get _ (show 0 < x.size by omega),if_pos rfl]
    simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds] using run

theorem repeat_case (free : idle m) (hq : Host.Reachable m 1 q) (ok : Neutral m q[0]!) (n : Nat) :
    ∃ p, Host.Reachable m n p ∧ ∀ j < p.size, p[j]! = q[0]! := by
  have fill (k : Nat) (le : k ≤ n) : ∃ p, Host.Reachable m n p ∧
      ∀ j < p.size, p[j]! = if j < k then q[0]! else fresh m := by
    induction k with
    | zero =>
      exact ⟨_,.initial,fun j hj => by rw [initial_get m (by simpa [initial] using hj),if_neg (by omega)]⟩
    | succ k ih =>
      obtain ⟨p,hp,state⟩ := ih (by omega)
      have size := (invariant free hp).1
      have bound : k < p.size := by omega
      refine ⟨_,replay_at free hp bound (by rw [state k bound,if_neg (by omega)]) ?_ hq,?_⟩
      · intro j hj _
        rw [state j hj]
        split
        · exact ok
        exact neutral_fresh free
      · intro j hj
        have lt : j < p.size := by simpa using hj
        rw [set_get _ lt,state _ lt]
        split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega
  obtain ⟨p,hp,state⟩ := fill n (Nat.le_refl n)
  have size := (invariant free hp).1
  exact ⟨p,hp,fun j hj => by rw [state j hj,if_pos (by omega)]⟩

def Complete (m : Model) (n : Nat) := Possible m n (fun p => p.all m.finished)

theorem complete_iff (free : idle m) (valid : releases m) (pos : 0 < n) :
    Complete m n ↔ Complete m 1 := by
  constructor
  · rintro ⟨p,hp,done⟩
    obtain ⟨q,hq,v⟩ := project free (compact (xs := [0]) (by simp) (by simpa)
      (k := 1) (by simp)) hp
    refine ⟨q,hq,Array.all_eq_true.mpr ?_⟩
    intro j hj
    have size := (invariant free hq).1
    obtain rfl : j = 0 := by omega
    rw [← getElem!_pos q 0 hj]
    change m.finished q[([0] : List Nat).idxOf 0]! = true
    rw [v.same 0 List.mem_cons_self,getElem!_pos p 0 (v.sel.src 0 List.mem_cons_self)]
    exact Array.all_eq_true.mp done _ _
  · rintro ⟨q,hq,done⟩
    have lt : 0 < q.size := by rw [(invariant free hq).1]; decide
    have fin : m.finished q[0]! := by rw [getElem!_pos q 0 lt]; exact Array.all_eq_true.mp done _ _
    obtain ⟨p,hp,state⟩ := repeat_case free hq (neutral_finish valid fin) n
    exact ⟨p,hp,Array.all_eq_true.mpr fun j hj => by rw [← getElem!_pos p j hj,state j hj]; exact fin⟩

-- In an independent flow a case with a pending expiry can block the
-- whole population. Otherwise a sink requires every case to be stuck.
private theorem stuck_iff (sep : m.capacities.isEmpty) :
    Host.Stuck m p ↔ ∀ i < p.size, Access m p i → Host.Stuck m #[p[i]!] := by
  constructor
  · rintro stuck i hi gate ⟨_,step⟩
    obtain ⟨j,c,e,ok,b,hb,safe,_,rfl⟩ := step_iff.mp step
    have lt : j < 1 := (access ok).1
    obtain rfl : j = 0 := by omega
    exact stuck ⟨_,step_iff.mpr ⟨_,_,_,(permission hi).mpr ⟨gate,ok⟩,b,hb,safe,
      by simp [allowed,List.isEmpty_iff.mp sep],rfl⟩⟩
  · rintro all ⟨_,step⟩
    obtain ⟨i,c,e,ok,b,hb,safe,_,rfl⟩ := step_iff.mp step
    obtain ⟨hi,gate⟩ := access ok
    exact all i hi gate ⟨_,step_iff.mpr ⟨_,_,_,((permission hi).mp ok).2,b,hb,safe,
      by simp [allowed,List.isEmpty_iff.mp sep],rfl⟩⟩

def Dead (m : Model) (n : Nat) := Possible m n (fun p => Host.Stuck m p ∧ ¬p.all m.finished)

private theorem extract_dead (free : idle m) (valid : releases m) (sep : m.capacities.isEmpty)
    (bad : Dead m n) : ∃ t, Host.Reachable m 1 #[t] ∧ Host.Stuck m #[t] ∧ ¬m.finished t := by
  obtain ⟨p,hp,stuck,no⟩ := bad
  have work : ∃ i < p.size, Access m p i ∧ ¬m.finished p[i]! := by
    cases h : Host.lock m p with
    | none =>
      simp only [Array.all_eq_true,Classical.not_forall] at no
      obtain ⟨i,hi,neg⟩ := no
      exact ⟨i,hi,.inl h,by rwa [getElem!_pos p i hi]⟩
    | some i =>
      obtain ⟨hi,due,_⟩ := (locked ..).mp h
      exact ⟨i,hi,.inr h,fun done => due (neutral_finish valid done).1⟩
  obtain ⟨i,hi,gate,neg⟩ := work
  obtain ⟨q,hq,v⟩ := project free (compact (xs := [i]) (by simp)
    (by simpa [(invariant free hp).1] using hi) (k := 1) (by simp)) hp
  have eq : q = #[p[i]!] := by
    apply Array.ext
    · exact (invariant free hq).1
    intro j hj hj'
    obtain rfl : j = 0 := by simpa using hj'
    rw [← getElem!_pos q 0 hj]
    simpa using v.same _ List.mem_cons_self
  exact ⟨_,eq ▸ hq,(stuck_iff sep).mp stuck _ hi gate,neg⟩

theorem dead_iff (free : idle m) (valid : releases m) (sep : m.capacities.isEmpty) (pos : 0 < n) :
    Dead m n ↔ Dead m 1 := by
  constructor
  · intro h
    obtain ⟨t,hp,stuck,neg⟩ := extract_dead free valid sep h
    exact ⟨_,hp,stuck,by simpa using neg⟩
  · intro h
    obtain ⟨t,hp,stuck,neg⟩ := extract_dead free valid sep h
    have unfinished {p : Population} (hi : 0 < p.size) (same : p[0]! = t) : ¬p.all m.finished := by
      intro done
      exact neg (same ▸ (show m.finished p[0]! by rw [getElem!_pos p 0 hi]; exact Array.all_eq_true.mp done _ _))
    by_cases clear : firstDue m t = none
    · obtain ⟨p,hq,state⟩ := repeat_case free hp ⟨clear,by simp [List.isEmpty_iff.mp sep]⟩ n
      have hi : 0 < p.size := by rwa [(invariant free hq).1]
      refine ⟨p,hq,(stuck_iff sep).mpr ?_,unfinished hi (state _ hi)⟩
      intro j hj _
      rw [state j hj]
      exact stuck
    obtain ⟨p,hq,v⟩ := project free (compact (xs := [0]) (by simp) (by simp) (k := n) (by simpa)) hp
    have same : p[0]! = t := v.same _ List.mem_cons_self
    have hi : 0 < p.size := by rwa [(invariant free hq).1]
    refine ⟨p,hq,(stuck_iff sep).mpr ?_,unfinished hi same⟩
    intro j hj active
    by_cases eq : j = 0
    · rw [eq,same]; exact stuck
    exact (clear (same ▸ (gate hj (one_due hq)).mp active 0 hi (Ne.symm eq))).elim



private def globalAtom (m : Model) : Observation → Bool
  | .finished none => releases m
  | .deadlock => releases m && m.capacities.isEmpty
  | _ => false

def globalCheck (m : Model) : Assertion → Bool
  | .eventually false (.atom o) | .always true (.neg (.atom o)) => globalAtom m o
  | _ => false

private theorem global_possible {o : Observation} (free : idle m) (pos : 0 < n)
    (ok : globalAtom m o) :
    Possible m n (fun p => Host.Atom m p o) ↔ Possible m 1 (fun p => Host.Atom m p o) := by
  cases o with
  | finished j => cases j with
    | none => exact complete_iff free ok pos
    | some => contradiction
  | deadlock =>
    obtain ⟨valid,sep⟩ := Bool.and_eq_true_iff.mp ok
    exact dead_iff free valid sep pos
  | state => contradiction

theorem global_iff {k : Nat} {a : Assertion} (free : idle m) (hn : 0 < n) (hk : 0 < k)
    (ok : globalCheck m a) : Host.Holds m a (initial m n) ↔ Host.Holds m a (initial m k) := by
  have eq (o : Observation) (h : globalAtom m o) :
      Solver.Until m false (fun _ => True) (fun p => Host.Atom m p o) (initial m n) ↔
      Solver.Until m false (fun _ => True) (fun p => Host.Atom m p o) (initial m k) := by
    rw [until_iff,until_iff]
    exact (global_possible free hn h).trans (global_possible free hk h).symm
  unfold globalCheck at ok
  split at ok
  · rename_i o; simpa [Host.Holds,Solver.Until] using eq o ok
  · rename_i o; simpa [Host.Holds,Solver.Until,Host.Over] using not_congr (eq o ok)
  contradiction

end Fox.Flow.Zone.Cutoff
