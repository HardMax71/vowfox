import Fox.Equivalence.Pending
import Fox.Flow.Zone.Bridge

/- The original lock fixes the next calls, even if an overdue period changed.
   Once it clears, check the zone dispatcher's decisions at every stored
   control. The invariant relates equal concrete populations at arbitrary
   ages. Dropping the work or the reset list could lose a reminder or let a
   returning participant inherit an earlier deadline. -/
namespace Fox.Equivalence.Followup

open Flow Fox.Portable.Linked Pending

variable {a b m : Flow.Model} {p : Population} {c : Case}

-- Check only the periods and completion flags seen at this control.
-- An earlier stage of the same participant can have a different timer.
private def current (a b : Flow.Model) (p : Population) :=
  p.toList.all fun c => decide (a.finished c = b.finished c) &&
    c.all fun s => decide (period a s = period b s)

/-- The zone dispatcher separates local decisions from stamping ages.
    Fixed offers give the full ordinary alphabet on this path. -/
def supported (a b : Flow.Model) :=
  Zone.dense a && Zone.dense b && decide (a.accepts = [] ∧ b.accepts = [] ∧
    a.edits = [] ∧ b.edits = [] ∧ a.offers = b.offers) &&
    a.offers.all fun e => e.2.tag != "after"

private theorem interface (h : supported a b) :
    a.accepts = [] ∧ b.accepts = [] ∧ a.edits = [] ∧ b.edits = [] ∧ a.offers = b.offers :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- Canonicalise the search root. The host keeps the original population. -/
def start (a : Flow.Model) (p : Population) :=
  if (pending a p).isSome then p else flat p

-- Project the zone entries before exploration. We quantify over all ages
-- at each control, so there is no need to allocate a matrix per timer.
private def deliveries (a : Flow.Model) (c : Case) : List Delivery :=
  inputs a c (fun _ => true) ++
    (Zone.timers a c).map fun (i,_) => (c[i-1]!.1,⟨"after",[]⟩)

private theorem entries (a : Flow.Model) (c : Case) :
    (Zone.entries a c).map Prod.fst = deliveries a c := by
  simp [Zone.entries,deliveries,Function.comp_def]

private def moves (a : Flow.Model) (p : Population) : List (Alarm ⊕ Linked.Action) :=
  match pending a p with
  | some y => [.inl y]
  | none => (List.range p.size).flatMap fun i =>
    (deliveries a p[i]!).map fun e => .inr (i,e)

deriving instance DecidableEq for Batch

-- Compare the decisions in Zone.batch_eq, including admission against
-- all cases. A wake must reset its timer. Exclude wake cascades that
-- could deliver to another overdue participant before its first reset.
private def compareBatch (a b : Flow.Model) (p : Population) (i : Nat) (e : Delivery) :
    Option Population :=
  match Flow.decision a p i e, Flow.decision b p i e with
  | .ok none, .ok none => if e.2.tag = "after" then none else some p
  | .ok (some r), .ok (some t) =>
    let dest := r.population[0]!
    if r = t ∧ watched a p[i]! r.watch = watched b p[i]! r.watch ∧
        retained a p[i]! dest r.reset = retained b p[i]! dest r.reset ∧
        (e.2.tag = "after" → watched a p[i]! r.watch = [] ∧ e.1 ∈ r.reset) then
      some (p.set! i (strip dest))
    else none
  | _, _ => none

def graph (a b : Flow.Model) (n : Nat) : Graph Population (Alarm ⊕ Linked.Action) where
  start := initial a n
  valid s := supported a b && s.size == n &&
    if (pending a s).isSome then decide (readings a s = readings b s ∧ pending a s = pending b s)
    else current a b s
  moves := moves a
  next s
    | .inl y => ((Pending.graph a b n).next s y).map (start a)
    | .inr (i,e) => compareBatch a b s i e

def Covered (a b : Flow.Model) (n : Nat) (p : Population) : Prop :=
  ∃ states, ((graph a b n).rooted (start a p)).check states = true

private def Periods (a b : Flow.Model) (c : Case) :=
  ∀ s ∈ c, period a s = period b s

private theorem Periods.advance (h : Periods a b c) (d : Nat) :
    Host.advance a c d = Host.advance b c d := by
  apply List.map_congr_left
  rintro ⟨nm,⟨⟨tag,f⟩,age,stack,credits⟩⟩ mem
  have eq := h _ mem
  simp only [period] at eq
  simp only [Host.tick,eq]

private theorem Periods.later (h : Periods a b c) (d : Nat) :
    Periods a b (Host.advance a c d) := by
  intro s mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have eq := h x hx
  simp only [Host.tick]
  split <;> exact eq

private theorem Periods.due (h : Periods a b c) : firstDue a c = firstDue b c := by
  let lag (m : Flow.Model) (s : String × Slot) := (s.1,overdue m s.1 s.2)
  let choose (top : Option String × Nat) (s : String × Nat) :=
    if s.2 > top.2 then (some s.1,s.2) else top
  have view (m : Flow.Model) :
      firstDue m c = ((c.map (lag m)).foldl choose (none,0)).1 := by
    rw [List.foldl_map]
    rfl
  have same : c.map (lag a) = c.map (lag b) := by
    apply List.map_congr_left
    intro s mem
    have eq := h s mem
    simp only [period] at eq
    simp only [lag,overdue,eq]
  rw [view a,view b,same]

private theorem quiet (m : Flow.Model) (p : Population) : pending m (flat p) = none := by
  have lock : Host.lock m (flat p) = none := by
    rw [Zone.unlocked]
    intro i hi
    rw [Zone.flat_get,Zone.due_none]
    intro j hj
    rw [getElem!_pos (strip p[i]!) j hj]
    simp [Zone.lag,overdue,strip]
  simp [pending,lock]

-- The observations use the actual ages. The period and completion tests
-- on a stripped row are enough to transport them back to its concrete cases.
private theorem data (h : current a b (flat p)) {c : Case} (mem : c ∈ p.toList) :
    a.finished c = b.finished c ∧ Periods a b c := by
  have hm : strip c ∈ (flat p).toList := by
    rw [flat,Array.toList_map]
    exact List.mem_map_of_mem mem
  obtain ⟨fin,clocks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ hm)
  constructor
  · simpa [Flow.Model.finished,strip,List.all_map,Function.comp_def] using of_decide_eq_true fin
  · intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp clocks (s.1,{s.2 with age := 0})
      (List.mem_map.mpr ⟨s,hs,rfl⟩))

private theorem lock_eq (h : current a b (flat p)) : Host.lock a p = Host.lock b p := by
  apply Option.ext
  intro i
  simp only [Host.lock,Array.findIdx?_eq_some_iff_getElem]
  simp only [fun (j : Nat) (hj : j < p.size) =>
    (data h (c := p[j]) (by simp)).2.due]

private theorem clocks (h : current a b (flat p)) :
    readings a p = readings b p ∧ pending a p = pending b p := by
  constructor
  · apply List.map_congr_left
    intro c mem
    apply List.map_congr_left
    intro s hs
    have eq := (data h mem).2 s hs
    simp only [period] at eq
    simp only [wakeIn,eq]
  · unfold pending
    rw [lock_eq h]
    cases he : Host.lock b p with
    | none => rfl
    | some i =>
      have bound := ((Zone.locked ..).mp he).1
      have eq := (data h (c := p[i]!) (by simp [getElem!_pos p i bound])).2.due
      simp only [Bind.bind,Option.bind,eq]

-- Scheduling samples a delay for admission. The worker runs the batch at
-- the full supplied delay. Both have the same winning participant.
private theorem gate (pa : m.accepts = []) (x : Input) (bound : x.index < p.size)
    (delay : (Host.lock m p).isSome → x.delay = 0) :
    Host.permits m p (Host.lock m p) (representative m p x) ↔
      Zone.Access m p x.index ∧ Zone.Allowed m p[x.index]! x.delay x.event := by
  rw [Host.permits_iff]
  cases h : Host.lock m p with
  | none =>
    simp [Host.Permitted,representative,pa,h,bound,Zone.Access,Zone.Allowed]
    constructor
    · rintro ⟨d,same,allow⟩
      rw [Host.firstDue_delay,same,← Host.firstDue_delay] at allow
      split at allow <;> rename_i eq <;> rw [eq] <;> exact allow
    · intro allow
      refine ⟨x.delay,rfl,?_⟩
      split at allow <;> rename_i eq <;> rw [eq] <;> exact allow
  | some i =>
    have zero := delay (by simp [h])
    obtain ⟨who,due⟩ := Option.ne_none_iff_exists'.mp ((Zone.locked ..).mp h).2.1
    have atZero (c : Case) : Host.atDelay m c 0 = c := by
      simp only [Host.atDelay,Nat.eq_zero_of_le_zero (Clock.le _ _ 0),Zone.advance_zero]
    simp [Host.Permitted,representative,pa,h,Zone.Access,Zone.Allowed,zero,atZero,Zone.advance_zero]
    by_cases eq : x.index = i
    · simp [eq,due]
    · simp [eq,Ne.symm eq]

private theorem allowed (support : supported a b) (h : Periods a b c) (d : Nat) (e : Delivery) :
    Zone.Allowed a c d e ↔ Zone.Allowed b c d e := by
  obtain ⟨pa,pb,ea,eb,offers⟩ := interface support
  unfold Zone.Allowed
  rw [(h.later d).due,h.advance]
  split
  · simp [Host.Incoming,pa,pb,offered,ea,eb,offers]
  · rfl

-- Check the complete batch first, then transport its delivery guards and
-- reset indices to the concrete selected case. Other cases never advance.
private theorem transfer {i d : Nat} {e : Delivery} {t : Population}
    (support : supported a b) (h : Periods a b p[i]!) (allow : Zone.Allowed a p[i]! d e)
    (ok : compareBatch a b (flat p) i e = some t) :
    batch a p i (Host.advance a p[i]! d) e = batch b p i (Host.advance b p[i]! d) e ∧
    ∀ r, batch a p i (Host.advance a p[i]! d) e = .ok r → flat (next p r) = t := by
  obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp support).1).1
  rw [Zone.batch_eq da allow,Zone.batch_eq db ((allowed support h d e).mp allow)]
  cases left : Flow.decision a (flat p) i e with
  | error => simp [compareBatch,left] at ok
  | ok r =>
    cases right : Flow.decision b (flat p) i e with
    | error => simp [compareBatch,left,right] at ok
    | ok u =>
      cases r <;> cases u <;> simp only [compareBatch,left,right] at ok
      · split at ok <;> try contradiction
        cases ok
        exact ⟨rfl,fun _ hr => by cases hr; rfl⟩
      · contradiction
      · contradiction
      · rename_i r u
        split at ok <;> try contradiction
        rename_i checks
        obtain ⟨rfl,watch,keep,_⟩ := checks
        cases ok
        simp only [Zone.flat_get] at watch keep
        have time : onTime a (Host.advance a p[i]! d) r.watch =
            onTime b (Host.advance b p[i]! d) r.watch := by
          simp only [onTime,Zone.strip_advance,watch,h.advance d]
        have same : applyBatch a p i (Host.advance a p[i]! d) r =
            applyBatch b p i (Host.advance b p[i]! d) r := by
          simp only [applyBatch,stamp,Zone.strip_advance,keep,h.advance d]
        constructor
        · simp only [time,same]
        · intro result hr
          simp only at hr
          split at hr <;> try contradiction
          cases hr
          exact Zone.flat_batch a p i (Host.advance a p[i]! d) r

variable {n : Nat} {root : Population} {states : List Population}

private theorem stable (ok : ((graph a b n).rooted root).check states)
    (hp : flat p ∈ states) : current a b (flat p) := by
  have v := ((Graph.closed ok).2 _ hp).1
  simpa only [Graph.rooted,graph,quiet,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using
    (Bool.and_eq_true_iff.mp v).2

private theorem submitted (ok : ((graph a b n).rooted root).check states)
    (hp : flat p ∈ states) (x : Input) :
    submit a p x = submit b p x ∧
      ∀ r, submit a p x = .ok r → flat (next p r) ∈ states := by
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 _ hp
  have support : supported a b :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  obtain ⟨pa,pb,_⟩ := interface support
  have h := stable ok hp
  by_cases bound : x.index < p.size
  · have periods := (data h (c := p[x.index]!) (by simp [getElem!_pos p x.index bound])).2
    by_cases zero : (Host.lock a p).isSome → x.delay = 0
    · have also : (Host.lock b p).isSome → x.delay = 0 := by rwa [← lock_eq h]
      have admit := gate pa x bound zero
      have right := gate pb x bound also
      rw [allowed support periods,Zone.Access,lock_eq h] at admit
      have same := Bool.eq_iff_iff.mpr (admit.trans right.symm)
      rw [← lock_eq h] at same
      have time : ((Host.lock a p).isSome && x.delay != 0) = false := by
        simp
        exact zero
      simp only [submit,Nat.not_le_of_lt bound,↓reduceIte,← lock_eq h,time,Bool.false_eq_true]
      rw [← same]
      by_cases permit : Host.permits a p (Host.lock a p) (representative a p x)
      · have allow := ((gate pa x bound zero).mp permit).2
        obtain ⟨g,entry,_⟩ := (Zone.choices ..).mp allow
        have mem : Sum.inr (x.index,x.event) ∈ moves a (flat p) := by
          simp only [moves,quiet]
          refine List.mem_flatMap.mpr ⟨x.index,List.mem_range.mpr (by simpa using bound),
            List.mem_map.mpr ⟨x.event,?_,rfl⟩⟩
          rw [Zone.flat_get,← entries]
          exact List.mem_map.mpr ⟨(x.event,g),entry,rfl⟩
        obtain ⟨t,mt,step⟩ := closed _ mem
        obtain ⟨sameBatch,post⟩ := transfer support periods allow
          (show compareBatch a b (flat p) x.index x.event = some t from step)
        simp only [permit,↓reduceIte]
        exact ⟨sameBatch,fun r eq => (post r eq).symm ▸ mt⟩
      · simp [permit]
    · obtain ⟨locked,late⟩ := Decidable.not_imp_iff_and_not.mp zero
      simp [submit,← lock_eq h,locked,late,Nat.not_le_of_lt bound]
  · simp [submit,Nat.le_of_not_gt bound]

private theorem observed (x : Input) (r : Option Batch) (h : current a b (flat (next p r))) :
    Portable.Linked.observe a p x r = Portable.Linked.observe b p x r := by
  simp only [Portable.Linked.observe,lock_eq h]
  cases hx : (next p r)[x.index]? with
  | none => rfl
  | some c =>
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hx
    have finish := (data h (c := c) (by rw [← eq]; simp)).1
    simp only [finish]
    cases he : Host.lock b (next p r) with
    | none => rfl
    | some i =>
      have hi := ((Zone.locked ..).mp he).1
      have due := (data h (c := (next p r)[i]!) (by simp [getElem!_pos (next p r) i hi])).2.due
      simp only [due]

private theorem follow (ok : ((graph a b n).rooted root).check states)
    (hp : flat p ∈ states) (x : Input) :
    attempt a p x = attempt b p x ∧ flat (attempt a p x).2 ∈ states := by
  obtain ⟨same,post⟩ := submitted ok hp x
  unfold attempt
  rw [← same]
  cases s : submit a p x with
  | error => exact ⟨rfl,hp⟩
  | ok r =>
    have nextMem := post r s
    simp only [observed x r (stable ok nextMem)]
    cases Portable.Linked.observe b p x r with
    | error => exact ⟨trivial,hp⟩
    | ok => exact ⟨trivial,nextMem⟩

-- Locked rows from the saved checkpoint keep exact ages. Later locks lie
-- in the same family as every other age vector for their control.
private def Holds (a : Flow.Model) (states : List Population) (p : Population) :=
  (p ∈ states ∧ (pending a p).isSome) ∨ flat p ∈ states

private theorem covers (h : start a p ∈ states) : Holds a states p := by
  unfold start at h
  split at h
  · exact .inl ⟨h,by assumption⟩
  · exact .inr h

private theorem initialLock (ok : ((graph a b n).rooted root).check states)
    (hp : p ∈ states) (locked : (pending a p).isSome) :
    readings a p = readings b p ∧ pending a p = pending b p := by
  have v := ((Graph.closed ok).2 _ hp).1
  simpa only [Graph.rooted,graph,locked,↓reduceIte,decide_eq_true_eq] using
    (Bool.and_eq_true_iff.mp v).2

private theorem successor (ok : ((graph a b n).rooted root).check states)
    (hp : Holds a states p) (x : Input) :
    attempt a p x = attempt b p x ∧ Holds a states (attempt a p x).2 := by
  rcases hp with ⟨mem,locked⟩ | control
  · obtain ⟨valid,closed⟩ := (Graph.closed ok).2 _ mem
    have support : supported a b :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    obtain ⟨pa,pb,_⟩ := interface support
    obtain ⟨y,due⟩ := Option.isSome_iff_exists.mp locked
    by_cases fire : x = wake y
    · subst x
      obtain ⟨t,mt,step⟩ := closed (.inl y) (by simp [Graph.rooted,graph,moves,due])
      change ((Pending.graph a b n).next p y).map (start a) = some t at step
      obtain ⟨s,woke,rfl⟩ := Option.map_eq_some_iff.mp step
      simp only [Pending.graph,Bind.bind,Option.bind] at woke
      cases eq : agree (Linked.call a p (wake y)) (Linked.call b p (wake y)) with
      | none => simp [eq] at woke
      | some u =>
        simp only [eq] at woke
        split at woke <;> try contradiction
        cases woke
        obtain ⟨o,left,right⟩ := agreed eq
        rw [successful left,successful right]
        exact ⟨rfl,covers mt⟩
    · have same := (initialLock ok mem locked).2
      obtain ⟨eq,held⟩ := refused (by simp [pa]) (by simp [pb]) due (same.symm.trans due) fire
      rw [held]
      exact ⟨eq,.inl ⟨mem,locked⟩⟩
  · obtain ⟨eq,nextMem⟩ := follow ok control x
    exact ⟨eq,.inr nextMem⟩

-- Pending.equalRuns uses a finite list of concrete populations. Here a
-- single member denotes every concrete population with that same control.
private theorem runs (ok : ((graph a b n).rooted root).check states)
    (hp : Holds a states p) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs ∧ Holds a states (turns (attempt a) p xs).2 := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,hp⟩
  | cons x xs ih =>
    obtain ⟨same,post⟩ := successor ok hp x
    obtain ⟨tail,mem⟩ := ih post
    simp only [turns,← same,← tail]
    exact ⟨trivial,mem⟩

/-- All finite continuations from this checkpoint preserve every typed
    attempt, the entire population, remaining delays and wake priority.
    The host still supplies the inputs and elapsed times. -/
theorem soundFrom (ok : ((graph a b n).rooted (start a root)).check states) (xs : List Input) :
    let l := turns (attempt a) root xs
    let r := turns (attempt b) root xs
    l = r ∧ readings a l.2 = readings b r.2 ∧ pending a l.2 = pending b r.2 := by
  obtain ⟨same,post⟩ := runs ok (covers (Graph.closed ok).1) xs
  simp only [← same]
  refine ⟨trivial,?_⟩
  rcases post with ⟨mem,locked⟩ | control
  · exact initialLock ok mem locked
  · exact clocks (stable ok control)

end Fox.Equivalence.Followup
