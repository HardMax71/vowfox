import Fox.Portable.FlowCheckpoint
import Fox.Flow.Runtime

/- An untimed cascade changes a single case. Only the final admission
   test reads other cases. Lift equal potentially admissible proposals
   to complete populations, including calls blocked by shared limits. -/
namespace Fox.Equivalence.Composition
open Flow Portable.Linked

local instance localityRecord : BEq Record := instBEqOfDecidableEq

def names (m : Flow.Model) := m.roles.map Prod.fst

def plain (m : Flow.Model) :=
  m.accepts.isEmpty && m.edits.isEmpty && m.roles.all (fun r => r.2.program.timers.isEmpty)

def context (a b : Flow.Model) :=
  plain a && plain b &&
  decide (names a = names b ∧ a.links = b.links ∧ a.offers = b.offers ∧
    a.avoid = b.avoid ∧ a.capacities = b.capacities) &&
  (names a).all fun k =>
    let r := (a.roles.lookup k).get!
    let t := (b.roles.lookup k).get!
    decide (r.finish = t.finish ∧ r.journal = t.journal)

variable {a b : Flow.Model} {c : Case} {k : String} {p : Population} {P : Case → Bool}

theorem lookup_mem {α : Type} [Inhabited α] {xs : Table α}
    (mem : k ∈ xs.map Prod.fst) : (k,(xs.lookup k).get!) ∈ xs := by
  cases h : xs.lookup k with
  | none =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    simpa using List.lookup_eq_none_iff.mp h x hx
  | some x =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]

private theorem missing {α : Type} {xs : Table α}
    (h : k ∉ xs.map Prod.fst) : xs.lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  exact bne_iff_ne.mpr (fun eq => h (List.mem_map.mpr ⟨p,hp,eq.symm⟩))

structure Context (a b : Flow.Model) : Prop where
  left : plain a
  right : plain b
  order : names a = names b
  links : a.links = b.links
  offers : a.offers = b.offers
  avoid : a.avoid = b.avoid
  limits : a.capacities = b.capacities
  finish : ∀ k, (a.roles.lookup k).get!.finish = (b.roles.lookup k).get!.finish
  journal : ∀ k, (a.roles.lookup k).get!.journal = (b.roles.lookup k).get!.journal

theorem shared (ok : context a b) : Context a b := by
  simp only [context,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨l,r⟩,order,links,offers,avoid,limits⟩,part⟩ := ok
  refine ⟨l,r,order,links,offers,avoid,limits,?_,?_⟩
  · intro j
    by_cases hj : j ∈ names a
    · exact (part j hj).1
    rw [missing hj,missing (order ▸ hj : j ∉ names b)]
  · intro j
    by_cases hj : j ∈ names a
    · exact (part j hj).2
    rw [missing hj,missing (order ▸ hj : j ∉ names b)]

def blank (m : Flow.Model) : Case := m.roles.map fun (a,_) => (a,{})

-- A case may itself require two units under a one-unit limit. Removing
-- all other cases gives a lower bound, even if an old holder is leaving.
theorem fitsAlone {i : Nat} (hi : i < p.size) (ok : allowed a (p.set! i c)) :
    allowed a #[c] := by
  apply List.all_eq_true.mpr
  intro item mem
  have bound : Host.totalUsage (p.set! i c) item.2.2 ≤ item.2.1 :=
    Zone.Cutoff.allowed_iff.mp ok item mem
  rw [Host.total_set hi] at bound
  simpa [Zone.Cutoff.load] using Nat.le_trans (Nat.le_add_left _ _) bound

-- Capacity rejection of an expiry is an error. Leave it to the real
-- admission check. Never hide an error evaluating a cascade.
def candidate (m : Flow.Model) (c : Case) (e : Delivery) : Check (Option Batch) :=
  if closedPort m c (e.1,e.2.tag) then .ok none
  else match localBatch m c e with
    | .ok (some z) =>
      if e.2.tag == "after" || allowed m #[z.population[0]!] then .ok (some z)
      else .ok none
    | r => r

structure Stable (a b : Flow.Model) (P : Case → Bool) : Prop extends Context a b where
  proposal : ∀ {c e}, P c → e ∈ a.offers → candidate a c e = candidate b c e ∧
    ∀ z, candidate a c e = .ok (some z) → P z.population[0]!

-- Only a comparison from fresh requires the blank case. A live review
-- proves that every member of its independently checked roster is covered.
structure Local (a b : Flow.Model) (P : Case → Bool) : Prop extends Stable a b P where
  start : P (blank a)

-- A stronger proof of raw cascade agreement discharges this test too.
theorem ofRaw (ctx : Context a b) {e : Delivery}
    (raw : localBatch a c e = localBatch b c e ∧
      ∀ z, localBatch a c e = .ok (some z) → P z.population[0]!) :
    candidate a c e = candidate b c e ∧
      ∀ z, candidate a c e = .ok (some z) → P z.population[0]! := by
  constructor
  · simp only [candidate,closedPort,ctx.finish,raw.1,allowed,ctx.limits]
    rfl
  intro z h
  apply raw.2
  unfold candidate at h
  repeat' split at h
  all_goals first | assumption | cases h
  assumption

theorem timers (h : plain a) (j : String) :
    (a.roles.lookup j).get!.program.timers = [] := by
  by_cases hj : j ∈ names a
  · exact List.isEmpty_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _
      (lookup_mem hj))
  rw [missing hj]
  rfl

theorem edits (h : plain a) : a.edits = [] :=
  List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

private theorem arrival (h : plain a) : a.accepts = [] :=
  List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private theorem quiet (h : plain a) (c : Case) : firstDue a c = none := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [firstDue,List.foldl_cons,selectDue,overdue,timers h] at *
    simpa using ih

private theorem unlocked (h : plain a) (p : Population) : Host.lock a p = none :=
  Array.findIdx?_eq_none_iff.mpr (by simp [quiet h])

private theorem advance (h : plain a) (c : Case) (dt : Nat) : Host.advance a c dt = c := by
  apply (List.map_congr_left (g := id) ?_).trans (List.map_id c)
  rintro ⟨j,⟨⟨tag,f⟩,age,stack,credits⟩⟩ _
  simp [Host.tick,timers h]

private theorem sparse (h : plain a) : Zone.dense a = false := by
  have empty : timedRoles a = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨j,r⟩ hj
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (j,r) hj
    simp_all
  simp [Zone.dense,empty]

private theorem request (h : plain a) (p : Population) (x : Input) :
    submit a p x = if x.index ≥ p.size then .error "case outside the population"
      else if x.event ∈ a.offers then batch a p x.index p[x.index]! x.event
      else .error s!"input {x.event.1}.{x.event.2.tag} is not permitted, check timer priority and declared inputs" := by
  by_cases hi : x.index ≥ p.size
  · simp [submit,hi]
  have ok : x.index < p.size := Nat.lt_of_not_ge hi
  simp only [submit,unlocked h,representative,arrival h,Host.atDelay,advance h,Host.permits,
    quiet h,Host.incoming,offered,edits h]
  simp [hi,ok]

def covered (P : Case → Bool) (p : Population) := p.toList.all P

private theorem replace (hp : covered P p) (hc : P c) (i : Nat) :
    covered P (p.set! i c) := by
  rw [Array.set!_eq_setIfInBounds]
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr ht)
  have size : j < p.size := by simpa using hj
  rw [Array.getElem_setIfInBounds size]
  split
  · exact hc
  · exact List.all_eq_true.mp hp _ (by simp)


-- Discarding an impossible local proposal is sound for every population.
-- Every remaining proposal must still pass admission in that population.
private def admitProposal (m : Flow.Model) (p : Population) (i : Nat) (e : Delivery)
    (proposal : Check (Option Batch)) : Check (Option Batch) := do
  let some z ← proposal | return none
  let some z ← Flow.admitted m p i e z | return none
  return some {z with population := p.set! i z.population[0]!}

private theorem batch_eq {i : Nat} {e : Delivery} (untimed : plain a) (hi : i < p.size) :
    batch a p i c e = admitProposal a p i e (candidate a c e) := by
  simp only [batch,sparse untimed,Bool.false_and,Bool.false_eq_true,ite_false,candidate]
  split
  · rfl
  change admitProposal a p i e (localBatch a c e) = _
  cases localBatch a c e with
  | error => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some z =>
      simp only
      split
      · rfl
      · rename_i blocked
        simp only [Bool.or_eq_true,not_or] at blocked
        have no : ¬allowed a (p.set! i z.population[0]!) := fun yes =>
          blocked.2 (fitsAlone hi yes)
        simp only [admitProposal,Flow.admitted,Bool.eq_false_iff.mpr no,blocked.1,Bind.bind,
          Except.bind,Pure.pure,Except.pure]
        rfl

-- Once a call commits, its entire local cascade can be reused wherever
-- the selected case is unchanged. The other cases still decide admission.
theorem committed_iff {x : Input} {o t} (h : plain a) :
    attempt a p x = (.ok o,t) ∧ o.committed ↔
      x.index < p.size ∧ x.event ∈ a.offers ∧ ∃ z,
      candidate a p[x.index]! x.event = .ok (some z) ∧
      o = ⟨true,z.population[0]!,a.finished z.population[0]!,z.work,none⟩ ∧
      t = p.set! x.index z.population[0]! ∧ allowed a t := by
  unfold attempt
  rw [request h]
  by_cases bound : x.index < p.size
  case neg => simp [Nat.le_of_not_gt bound,bound]
  by_cases offered : x.event ∈ a.offers
  case neg => simp [Nat.not_le.mpr bound,offered]
  simp only [Nat.not_le.mpr bound,bound,offered,ite_false,ite_true,true_and,batch_eq h bound]
  have selected (c : Case) : (p.set! x.index c)[x.index]? = some c := by
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt bound]
  cases localResult : candidate a p[x.index]! x.event with
  | error => simp [admitProposal,Bind.bind,Except.bind]
  | ok r =>
    cases r with
    | none =>
      simp [admitProposal,Portable.Linked.observe,next,unlocked h,Array.getElem?_eq_getElem bound,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
      grind
    | some z =>
      cases fits : allowed a (p.set! x.index z.population[0]!) <;>
        simp [admitProposal,Flow.admitted,fits,Portable.Linked.observe,next,unlocked h,selected,
          work,Bind.bind,Except.bind,Pure.pure,Except.pure,
          -Array.set!_eq_setIfInBounds]
      · split <;> simp <;> grind
      · grind

namespace Stable
variable (h : Stable a b P)
include h

private theorem deliver {e i} (hi : i < p.size) (hc : P c) (he : e ∈ a.offers)
    (hp : covered P p) :
    batch a p i c e = batch b p i c e ∧
    ∀ result, batch a p i c e = .ok result → covered P (next p result) := by
  obtain ⟨eq,closed⟩ := h.proposal hc he
  rw [batch_eq h.left hi,batch_eq h.right hi]
  constructor
  · simp only [admitProposal,eq,Flow.admitted,allowed,h.limits]
  intro result committed
  simp only [admitProposal,Bind.bind,Except.bind,Pure.pure,Except.pure] at committed
  cases e1 : candidate a c e with
  | error => simp [e1] at committed
  | ok r =>
    cases r with
    | none => simp [e1] at committed; subst result; exact hp
    | some z =>
      have keep : ∀ t, Flow.admitted a p i e z = .ok (some t) → t = z := by
        intro t ht
        simp only [Flow.admitted,Pure.pure,Except.pure] at ht
        repeat' first | split at ht | contradiction
        all_goals cases ht
        rfl
      simp only [e1] at committed
      cases e2 : Flow.admitted a p i e z with
      | error => simp [e2] at committed
      | ok r =>
        cases r with
        | none => simp [e2] at committed; subst result; exact hp
        | some t =>
          obtain rfl := keep t e2
          simp [e2] at committed
          subst result
          exact replace hp (closed _ e1) _

private theorem same (hp : covered P p) (x : Input) :
    attempt a p x = attempt b p x ∧ covered P (attempt a p x).2 := by
  have sub : submit a p x = submit b p x ∧
      ∀ result, submit a p x = .ok result → covered P (next p result) := by
    rw [request h.left,request h.right,← h.offers]
    split
    · exact ⟨rfl,by intro _ eq; cases eq⟩
    · rename_i hi
      split
      · rename_i mem
        have inRange := Nat.lt_of_not_ge hi
        have hc := List.all_eq_true.mp hp p[x.index]! (by simp [getElem!_pos p x.index inRange])
        exact h.deliver inRange hc mem hp
      · exact ⟨rfl,by intro _ eq; cases eq⟩
  have obs : Portable.Linked.observe a p x = Portable.Linked.observe b p x := by
    funext result
    simp only [Portable.Linked.observe,unlocked h.left,unlocked h.right,Flow.Model.finished,h.finish]
  unfold attempt
  rw [← sub.1,← obs]
  refine ⟨rfl,?_⟩
  cases eq : submit a p x with
  | error => exact hp
  | ok r =>
    dsimp only
    cases Portable.Linked.observe a p x r with
    | error => exact hp
    | ok => exact sub.2 _ eq

theorem sound (hp : covered P p) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨eq,closed⟩ := h.same hp x
    simp only [turns,← eq,ih closed]

end Stable

namespace Local
variable (h : Local a b P)
include h

theorem sound (hp : covered P p) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs := h.toStable.sound hp xs

theorem fresh (n : Nat) : covered P (initial a n) := by
  apply List.all_eq_true.mpr
  intro t ht
  have mem : t ∈ initial a n := by simpa using ht
  obtain ⟨_,rfl⟩ := Array.mem_replicate.mp mem
  exact h.start

theorem fromFresh (n : Nat) (xs : List Input) :
    turns (attempt a) (initial a n) xs = turns (attempt b) (initial b n) xs := by
  have init (m : Flow.Model) :
      initial m n = Array.replicate n ((names m).map fun k => (k,({} : Slot))) := by
    simp [initial,names,Function.comp_def]
  rw [h.sound (h.fresh n),init a,init b,h.order]

end Local
end Fox.Equivalence.Composition
