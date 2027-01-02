import Fox.Equivalence.Linked
import Fox.Flow.Zone.Dispatch
import Fox.Portable.Call

/- For live populations only. At a lock there is exactly one possible wake.
   After the lock clears, this check requires every inlet to be closed and
   every timer inactive. It never uses a fresh-run sample as evidence. -/
namespace Fox.Equivalence.Pending
open Flow Fox.Portable.Linked

variable {m a b : Flow.Model} {p : Population}

def interface (a b : Flow.Model) :=
  decide (a.accepts = b.accepts ∧ a.offers = b.offers ∧ a.edits = [] ∧ b.edits = []) &&
    a.accepts.all fun e => e.2 != "after" && decide (Host.schema a e = Host.schema b e)

private def inlets (m : Flow.Model) := m.accepts ++ m.offers.map fun e => (e.1,e.2.tag)

def settled (m : Flow.Model) (p : Population) :=
  Linked.ready m p && p.toList.all fun c => m.finished c && (inlets m).all (closedPort m c)

-- Raw inputs are canonicalised before admission. This preserves the port.
private def port (x : Delivery) : Endpoint := (x.1,x.2.tag)

private theorem representative_port (m : Flow.Model) (p : Population) (x : Input) :
    port (representative m p x).input = port x.event := by
  simp only [port,representative]
  split <;> rfl

theorem quiet_gate (ready : Linked.ready m p) (x : Input) (bound : x.index < p.size) :
    Host.permits m p (Host.lock m p) (representative m p x) =
      Host.incoming m p[x.index]! (representative m p x).input := by
  obtain ⟨idle,all⟩ := Bool.and_eq_true_iff.mp ready
  have lock := Option.isNone_iff_eq_none.mp idle
  have still := Linked.still (List.all_eq_true.mp all p[x.index]!
    (by simp [getElem!_pos p x.index bound]))
  have noDue := (Zone.unlocked ..).mp lock x.index bound
  apply Bool.eq_iff_iff.mpr
  rw [Host.permits_iff,Host.incoming_iff]
  simp only [Host.Permitted,lock,representative,Host.atDelay,still,noDue,bound]
  simp

private def answer (m : Flow.Model) (p : Population) (x : Input) : Check Portable.Linked.Observation :=
  if x.index ≥ p.size then .error "case outside the population"
  else if Host.incoming m p[x.index]! (representative m p x).input then
    .ok ⟨false,p[x.index]!,true,[],none⟩
  else .error s!"input {x.event.1}.{x.event.2.tag} is not permitted, check timer priority and declared inputs"

private theorem at_rest (ok : settled m p) (edits : m.edits = []) (x : Input) :
    attempt m p x = (answer m p x,p) := by
  by_cases bound : x.index < p.size
  · have mem : p[x.index]! ∈ p.toList := by simp [getElem!_pos p x.index bound]
    obtain ⟨ready,closed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨idle,all⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨finish,ports⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp closed _ mem)
    have lock := Option.isNone_iff_eq_none.mp idle
    have still := Linked.still (List.all_eq_true.mp all _ mem)
    unfold attempt submit answer
    rw [quiet_gate ready x bound]
    simp only [Nat.not_le_of_lt bound,↓reduceIte,lock,Option.isSome_none,Bool.false_and,
      Bool.false_eq_true,still]
    by_cases incoming : Host.incoming m p[x.index]! (representative m p x).input
    · rw [ite_eq_left incoming,ite_eq_left incoming]
      have valid : port x.event ∈ inlets m := by
        rw [← representative_port m p x]
        rcases Host.incoming_iff.mp incoming with off | ⟨e,he,_,_,eq⟩
        · simp only [offered,edits,List.flatMap_nil,List.append_nil] at off
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_,off,rfl⟩)
        · rw [← eq]
          exact List.mem_append_left _ he
      have stop := List.all_eq_true.mp ports _ valid
      simp only [port] at stop
      simp [batch,stop,Portable.Linked.observe,next,lock,Array.getElem?_eq_getElem bound,
        ← getElem!_pos p x.index bound,finish,work,Pure.pure,Except.pure]
    · rw [ite_eq_right incoming,ite_eq_right incoming]
  · simp [attempt,submit,answer,Nat.le_of_not_gt bound]

private theorem answers (ok : interface a b) (p : Population) (x : Input) :
    answer a p x = answer b p x := by
  obtain ⟨data,ports⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨accepts,offers,edA,edB⟩ := of_decide_eq_true data
  have schema (ep) (mem : ep ∈ a.accepts) : Host.schema a ep = Host.schema b ep :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ports _ mem)).2
  have keys : fixedKeys a = fixedKeys b := by unfold fixedKeys; rw [offers]
  have same : (representative a p x).input = (representative b p x).input := by
    simp only [representative,← accepts]
    split
    · rename_i mem
      simp only [Host.message,schema _ (List.contains_iff_mem.mp mem),keys]
    · rfl
  have incoming (c e) : Host.incoming a c e = Host.incoming b c e := by
    apply Bool.eq_iff_iff.mpr
    simp only [Host.incoming_iff,Host.Incoming,offered,edA,edB,List.flatMap_nil,
      offers,← accepts]
    apply or_congr_right
    apply exists_congr
    intro ep
    apply and_congr_right
    intro mem
    simp only [Host.message,schema _ mem,keys]
  simp only [answer,same,incoming]

abbrev Alarm := Nat × String

def pending (m : Flow.Model) (p : Population) : Option Alarm := do
  let i ← Host.lock m p
  let who ← firstDue m p[i]!
  return (i,who)

def wake (y : Alarm) : Input := ⟨y.1,0,y.2,⟨"after",[]⟩⟩

private theorem selected {y : Alarm} (ok : pending m p = some y) :
    Host.lock m p = some y.1 ∧ firstDue m p[y.1]! = some y.2 := by
  cases h : Host.lock m p with
  | none => simp [pending,h] at ok
  | some i =>
    cases h' : firstDue m p[i]! <;> simp [pending,h,h'] at ok
    subst y
    exact ⟨rfl,h'⟩

private theorem only_wake {y : Alarm} (ok : pending m p = some y)
    (internal : (y.2,"after") ∉ m.accepts) {x : Input}
    (dt : x.delay = 0)
    (allow : Host.permits m p (Host.lock m p) (representative m p x)) : x = wake y := by
  obtain ⟨lock,first⟩ := selected ok
  have allowed := Host.permits_iff.mp allow
  simp only [Host.Permitted,lock] at allowed
  obtain ⟨index,_,who,due,event⟩ := allowed
  change x.index = y.1 at index
  rw [show (representative m p x).index = y.1 from index,first] at due
  cases due
  have ep : port x.event = (y.2,"after") := by rw [← representative_port m p x,event]; rfl
  have literal : (representative m p x).input = x.event := by
    have denied : (x.event.1,x.event.2.tag) ∉ m.accepts := by
      change port x.event ∉ _
      rw [ep]
      exact internal
    simp [representative,denied]
  rw [literal] at event
  cases x
  simp_all only [wake]

theorem refused {y : Alarm} (ia : (y.2,"after") ∉ a.accepts)
    (ib : (y.2,"after") ∉ b.accepts) (ha : pending a p = some y)
    (hb : pending b p = some y) {x : Input} (diff : x ≠ wake y) :
    attempt a p x = attempt b p x ∧ (attempt a p x).2 = p := by
  simp only [attempt,submit,(selected ha).1,(selected hb).1,Option.isSome_some,Bool.true_and]
  by_cases bound : x.index ≥ p.size
  · simp [bound]
  by_cases dt : x.delay = 0
  · have noA := mt (only_wake ha ia dt) diff
    have noB := mt (only_wake hb ib dt) diff
    rw [(selected ha).1] at noA
    rw [(selected hb).1] at noB
    simp [bound,dt,noA,noB]
  simp [bound,dt]

-- Records store the exact age. The remaining delay is computed using the
-- edition, so equality of those records alone would miss a changed wake.
def readings (m : Flow.Model) (p : Population) :=
  p.toList.map fun c => c.map fun e => wakeIn m e.1 e.2

-- Equal blocked replies cannot justify leaving a wake pending forever.
def dueCount (m : Flow.Model) (p : Population) :=
  (readings m p).flatten.count (some 0)

def graph (a b : Flow.Model) (n : Nat) : Graph Population Alarm where
  start := initial a n
  valid s := interface a b && s.size == n && decide (readings a s = readings b s) &&
    decide (pending a s = pending b s) &&
    ((pending a s).isSome || (settled a s && settled b s))
  moves s := (pending a s).toList
  next s i := do
    let t ← agree (Linked.call a s (wake i)) (Linked.call b s (wake i))
    if dueCount a t < dueCount a s then some t else none

theorem successful {x o t} (ok : Linked.call m p x = some (o,t)) :
    attempt m p x = (.ok o,t) := by
  unfold Linked.call at ok
  split at ok
  · cases ok
    assumption
  · contradiction

private theorem forced {root n states} (ok : ((graph a b n).rooted root).check states)
    {s} (hs : s ∈ states) {y} (h : pending a s = some y) :
    ∃ t ∈ states, dueCount a t < dueCount a s ∧ ∃ o,
      attempt a s (wake y) = (.ok o,t) ∧ attempt b s (wake y) = (.ok o,t) := by
  obtain ⟨t,mem,step⟩ := ((Graph.closed ok).2 s hs).2 y (by simp [Graph.rooted,graph,h])
  simp only [Graph.rooted,graph,Bind.bind,Option.bind] at step
  cases eq : agree (Linked.call a s (wake y)) (Linked.call b s (wake y)) with
  | none => simp [eq] at step
  | some next =>
    simp only [eq] at step
    split at step <;> try contradiction
    rename_i less
    cases step
    obtain ⟨o,left,right⟩ := agreed eq
    exact ⟨_,mem,less,o,successful left,successful right⟩

private theorem successor {root n states} (ok : ((graph a b n).rooted root).check states)
    {s} (hs : s ∈ states) (x : Input) :
    (attempt a s x = attempt b s x ∧ (attempt a s x).2 ∈ states) ∧
      ((attempt a s x).2 = s ∨ dueCount a (attempt a s x).2 < dueCount a s) := by
  obtain ⟨valid,_⟩ := (Graph.closed ok).2 s hs
  simp only [Graph.rooted,graph,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨iface,_⟩,_⟩,same⟩,rest⟩ := valid
  obtain ⟨data,ports⟩ := Bool.and_eq_true_iff.mp iface
  obtain ⟨accepts,_,edA,edB⟩ := of_decide_eq_true data
  cases h : pending a s with
  | none =>
    have done : settled a s ∧ settled b s := by simpa [h] using rest
    rw [at_rest done.1 edA,at_rest done.2 edB,answers iface]
    exact ⟨⟨rfl,hs⟩,.inl rfl⟩
  | some y =>
    by_cases fire : x = wake y
    · subst x
      obtain ⟨_,mem,less,_,left,right⟩ := forced ok hs h
      rw [left,right]
      exact ⟨⟨rfl,mem⟩,.inr less⟩
    · have internal : (y.2,"after") ∉ a.accepts := by
        intro mem
        have denied := (List.all_eq_true.mp ports _ mem)
        simp at denied
      obtain ⟨eq,held⟩ := refused internal (by rw [← accepts]; exact internal) h
        (same.symm.trans h) fire
      exact ⟨⟨eq,held.symm ▸ hs⟩,.inl held⟩

theorem equalRuns {states : List Population}
    (step : ∀ s ∈ states, ∀ x, attempt a s x = attempt b s x ∧ (attempt a s x).2 ∈ states)
    (start : p ∈ states) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs ∧ (turns (attempt a) p xs).2 ∈ states := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,start⟩
  | cons x xs ih =>
    obtain ⟨same,next⟩ := step p start x
    obtain ⟨tail,mem⟩ := ih next
    simp only [turns,← same,← tail]
    exact ⟨trivial,mem⟩

-- Quantifying over all finite words also checks the readings after
-- every prefix, including the empty one and rejected attempts.
theorem soundFrom {root n states} (ok : ((graph a b n).rooted root).check states)
    (xs : List Input) :
    let l := turns (attempt a) root xs
    let r := turns (attempt b) root xs
    l = r ∧ readings a l.2 = readings b r.2 ∧ pending a l.2 = pending b r.2 := by
  obtain ⟨same,mem⟩ := equalRuns (p := root) (fun _ hs x => (successor ok hs x).1) (Graph.closed ok).1 xs
  have last := ((Graph.closed ok).2 _ mem).1
  simp only [Graph.rooted,graph,Bool.and_eq_true,decide_eq_true_eq] at last
  simp only [← same]
  exact ⟨trivial,last.1.1.2,last.1.2⟩

-- Weak fairness concerns the actual zero-delay wake of the selected
-- participant. It imposes no upper bound on the number of failed calls.
def Fair (m : Flow.Model) (p : Nat → Population) (x : Nat → Input) : Prop :=
  ∀ i y, (∀ j ≥ i, pending m (p j) = some y) → ∃ j ≥ i, x j = wake y

-- A closed pending graph permits retries. Even on an infinite stream of
-- attempts, every participant finishes if the host serves persistent wakes.
theorem completion {root n states} (ok : ((graph a b n).rooted root).check states)
    {p : Nat → Population} {x : Nat → Input} (start : p 0 = root)
    (run : ∀ i, p (i+1) = (attempt b (p i) (x i)).2) (fair : Fair b p x) :
    (∀ i, attempt a (p i) (x i) = attempt b (p i) (x i)) ∧
    ∃ i, settled a (p i) ∧ settled b (p i) ∧ ∀ j ≥ i, p j = p i := by
  have mem (i : Nat) : p i ∈ states := by
    induction i with
    | zero => rw [start]; exact (Graph.closed ok).1
    | succ i ih =>
      have step := (successor ok ih (x i)).1
      rw [run,← step.1]
      exact step.2
  have same (i) := (successor ok (mem i) (x i)).1.1
  refine ⟨same,?_⟩
  obtain ⟨i,_,least⟩ := (measure fun k => dueCount a (p k)).wf.has_min Set.univ Set.univ_nonempty
  have minimal (j : Nat) : ¬dueCount a (p j) < dueCount a (p i) := least j (Set.mem_univ _)
  have fixed (j : Nat) (later : j ≥ i) : p j = p i := by
    induction j, later using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      have step := (successor ok (mem j) (x j)).2
      rw [same,← run,ih] at step
      exact step.resolve_right (minimal _)
  have valid := ((Graph.closed ok).2 _ (mem i)).1
  have clear : pending a (p i) = none := by
    cases h : pending a (p i) with
    | none => rfl
    | some y =>
      have both : pending a (p i) = pending b (p i) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
      obtain ⟨j,later,delivered⟩ := fair i y (fun k hk => by rw [fixed k hk,← both,h])
      obtain ⟨_,_,less,_,_,right⟩ := forced ok (mem i) h
      apply False.elim (minimal (j+1) ?_)
      rw [run,delivered,fixed j later,right]
      exact less
  have done : settled a (p i) ∧ settled b (p i) := by
    simpa [Graph.rooted,graph,clear] using (Bool.and_eq_true_iff.mp valid).2
  exact ⟨i,done.1,done.2,fixed⟩

-- A changed population implies a genuine commit. Failed attempts and
-- business blocks both leave the caller's saved value unchanged.
private theorem accepted {x o t} (ok : attempt m p x = (.ok o,t)) (changed : p ≠ t) :
    accept m p x = .ok t := by
  unfold attempt at ok
  unfold accept
  cases h : submit m p x with
  | error => simp [h] at ok
  | ok r =>
    cases seen : Portable.Linked.observe m p x r with
    | error => simp [h,seen] at ok
    | ok =>
      cases r <;> simp [h,seen,next] at ok ⊢
      · exact (changed ok.2).elim
      · exact ok.2

-- Supplying the forced inputs drains the lock in at most one call per
-- overdue participant. The host still has to make those calls.
theorem drains {root n states} (ok : ((graph a b n).rooted root).check states) :
    ∃ ys : List Alarm, ys.length ≤ dueCount a root ∧ ∃ t,
      Portable.restore (accept a) root (ys.map wake) = .ok t ∧
      Portable.restore (accept b) root (ys.map wake) = .ok t ∧ settled a t ∧ settled b t := by
  have drain (fuel : Nat) (s : Population) (hs : s ∈ states) (limit : dueCount a s ≤ fuel) :
      ∃ ys : List Alarm, ys.length ≤ fuel ∧ ∃ t,
        Portable.restore (accept a) s (ys.map wake) = .ok t ∧
        Portable.restore (accept b) s (ys.map wake) = .ok t ∧ settled a t ∧ settled b t := by
    induction fuel using Nat.strongRecOn generalizing s with
    | ind fuel ih =>
      cases h : pending a s with
      | none =>
        have valid := ((Graph.closed ok).2 s hs).1
        exact ⟨[],by simp,s,rfl,rfl,by simpa [Graph.rooted,graph,h] using (Bool.and_eq_true_iff.mp valid).2⟩
      | some y =>
        obtain ⟨t,mem,lt,_,left,right⟩ := forced ok hs h
        have changed : s ≠ t := by rintro rfl; omega
        obtain ⟨ys,len,u,ra,rb,done⟩ := ih (dueCount a t) (by omega) t mem (by omega)
        refine ⟨y :: ys,by simp; omega,u,?_,?_,done⟩
        · simpa only [List.map_cons,Portable.restore,accepted left changed] using ra
        · simpa only [List.map_cons,Portable.restore,accepted right changed] using rb
  exact drain _ _ (Graph.closed ok).1 (Nat.le_refl _)

end Fox.Equivalence.Pending
