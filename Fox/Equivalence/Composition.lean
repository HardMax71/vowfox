import Fox.Portable.FlowCheckpoint

/- A child guarantee only mentions two local decision procedures. The
   parent must justify every assumption, including deliveries created
   inside a cascade. No population graph occurs in the certificate. -/
namespace Fox.Equivalence.Composition
open Flow Portable.Linked

local instance : BEq Slot := instBEqOfDecidableEq
local instance : BEq Record := instBEqOfDecidableEq

structure Summary where
  states : List Slot := [{}]
  inputs : List Record := []
  outputs : List Record := []

-- Concrete fields are fixed points of the case's key normalisation.
-- A negative representative might be renamed by another participant.
def concrete (s : Slot) :=
  s.stack.isEmpty && s.state.fields.all fun (_,v) => decide (v = .num (v.val []) ∧ 0 ≤ v.val [])

def child (r t : Role) (s : Summary) :=
  decide (({} : Slot) ∈ s.states) &&
  s.states.all fun x => concrete x && s.inputs.all fun e =>
    match x.turn r false e, x.turn t false e with
    | .ok l, .ok u => decide (l = u ∧ l.after x ∈ s.states) &&
        l.work.all fun w => decide (w ∈ s.outputs)
    | _,_ => false

theorem guarantee {r t s} (ok : child r t s) {x e} (hx : x ∈ s.states) (he : e ∈ s.inputs) :
    ∃ answer, x.turn r false e = .ok answer ∧ x.turn t false e = .ok answer ∧
      answer.after x ∈ s.states ∧ ∀ w ∈ answer.work, w ∈ s.outputs := by
  simp only [child,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have pair := (ok.2 x hx).2 e he
  split at pair
  · rename_i l u hl hu
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pair
    exact ⟨l,hl,hu.trans (congrArg Except.ok pair.1.1.symm),pair.1.2,pair.2⟩
  · contradiction

abbrev Book := Table Summary

def summary (d : Book) (k : String) := (d.lookup k).getD {}
def names (m : Flow.Model) := m.roles.map Prod.fst

def covers (m : Flow.Model) (d : Book) (e : Delivery) :=
  decide (e.1 ∈ names m ∧ e.2 ∈ (summary d e.1).inputs)

-- Nothing about the caller is assumed by the individual child checks.
def children (a b : Flow.Model) (d : Book) :=
  (names a).all fun k => child (a.roles.lookup k).get! (b.roles.lookup k).get! (summary d k)

def plain (m : Flow.Model) :=
  m.accepts.isEmpty && m.edits.isEmpty && m.roles.all (fun r => r.2.program.timers.isEmpty)

def context (a b : Flow.Model) :=
  plain a && plain b &&
  decide (names a = names b ∧ a.links = b.links ∧ a.offers = b.offers ∧
    a.avoid = b.avoid ∧ a.capacities = b.capacities)

def parent (a b : Flow.Model) (d : Book) :=
  context a b && a.offers.all (covers a d) &&
  (names a).all fun k =>
    let r := (a.roles.lookup k).get!
    let t := (b.roles.lookup k).get!
    decide (r.finish = t.finish ∧ r.journal = t.journal) &&
    (summary d k).outputs.all fun w =>
      (Cascade.forward a.links k w).all (covers a d)

def check (a b : Flow.Model) (d : Book) := parent a b d && children a b d

theorem assemble {a b : Flow.Model} {d : Book} (wiring : parent a b d)
    (localProofs : ∀ k ∈ names a,
      child (a.roles.lookup k).get! (b.roles.lookup k).get! (summary d k)) : check a b d :=
  Bool.and_eq_true_iff.mpr ⟨wiring,List.all_eq_true.mpr localProofs⟩

/-- Reuse the local proofs in a different context, checking just the
    connections, constraints and caller assumptions of the new pair. -/
theorem rebind {a b x y : Flow.Model} {d : Book} (proved : children a b d)
    (left : x.roles = a.roles) (right : y.roles = b.roles)
    (discharged : parent x y d) : check x y d := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨discharged,by simpa only [children,names,left,right] using proved⟩

def fits (a : Flow.Model) (d : Book) (c : Case) :=
  decide (c.map Prod.fst = names a) &&
    c.all fun (k,x) => decide (x ∈ (summary d k).states)

def supports (a : Flow.Model) (d : Book) (p : Population) :=
  p.toList.all (fits a d)

variable {a b : Flow.Model} {d : Book} {c : Case} {k : String} {p : Population}

private theorem lookup_mem {α : Type} [Inhabited α] {xs : Table α}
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

private theorem lookup_fit (hc : fits a d c) (hk : k ∈ names a) :
    (c.lookup k).get! ∈ (summary d k).states := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  exact hc.2 _ (lookup_mem (hc.1.symm ▸ hk : k ∈ c.map Prod.fst))

private theorem update (hc : fits a d c) {x} (hx : x ∈ (summary d k).states) :
    fits a d (c.map fun (j,v) => (j,if j == k then x else v)) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc ⊢
  refine ⟨?_,?_⟩
  · simpa only [List.map_map,Function.comp_def] using hc.1
  intro z hz
  obtain ⟨⟨j,v⟩,mem,rfl⟩ := List.mem_map.mp hz
  by_cases eq : j = k
  · subst j; simpa using hx
  · simpa [eq] using hc.2 (j,v) mem

private theorem fixed (ok : children a b d) (hc : fits a d c) :
    Flow.normalize c = c := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  apply (List.map_congr_left (g := id) ?_).trans (List.map_id c)
  rintro ⟨k,s⟩ mem
  have hk : k ∈ names a := hc.1 ▸ List.mem_map.mpr ⟨(k,s),mem,rfl⟩
  have localOk := List.all_eq_true.mp ok k hk
  have hx : concrete s := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp localOk).2 s (hc.2 (k,s) mem))).1
  simp only [concrete,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at hx
  have fields : s.state.fields.map (fun (j,v) =>
      (j,Expr.num (Key.normalize (liveKeys c) (v.val [])))) = s.state.fields := by
    apply (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    rintro ⟨j,v⟩ h
    obtain ⟨he,hp⟩ := of_decide_eq_true (hx.2 (j,v) h)
    simp only [Key.normalize,ite_eq_right (Int.not_lt.mpr hp),id_eq]
    exact congrArg (j,·) he.symm
  simp only [id_eq,hx.1,List.map_nil,fields]
  exact congrArg (fun stack => (k,{s with stack})) hx.1.symm


private structure Valid (a b : Flow.Model) (d : Book) : Prop where
  left : plain a
  right : plain b
  order : names a = names b
  links : a.links = b.links
  offers : a.offers = b.offers
  avoid : a.avoid = b.avoid
  limits : a.capacities = b.capacities
  publicInput : ∀ e ∈ a.offers, covers a d e
  finish : ∀ k, (a.roles.lookup k).get!.finish = (b.roles.lookup k).get!.finish
  journal : ∀ k, (a.roles.lookup k).get!.journal = (b.roles.lookup k).get!.journal
  internal : ∀ k ∈ names a, ∀ w ∈ (summary d k).outputs, ∀ e,
    Cascade.forward a.links k w = some e → covers a d e
  all : children a b d

private theorem valid (ok : check a b d) : Valid a b d := by
  obtain ⟨parentOk,all⟩ := Bool.and_eq_true_iff.mp ok
  simp only [parent,context,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at parentOk
  obtain ⟨⟨⟨⟨l,r⟩,order,links,offers,avoid,limits⟩,off⟩,part⟩ := parentOk
  refine ⟨l,r,order,links,offers,avoid,limits,off,?_,?_,?_,all⟩
  · intro j
    by_cases hj : j ∈ names a
    · exact (part j hj).1.1
    rw [missing hj,missing (order ▸ hj : j ∉ names b)]
  · intro j
    by_cases hj : j ∈ names a
    · exact (part j hj).1.2
    rw [missing hj,missing (order ▸ hj : j ∉ names b)]
  · intro j hj w hw e link
    have := (part j hj).2 w hw
    simpa [link] using this

private theorem timers (h : plain a) (j : String) :
    (a.roles.lookup j).get!.program.timers = [] := by
  by_cases hj : j ∈ names a
  · exact List.isEmpty_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _
      (lookup_mem hj))
  rw [missing hj]
  rfl

private theorem edits (h : plain a) : a.edits = [] :=
  List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

private theorem arrival (h : plain a) : a.accepts = [] :=
  List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private theorem routed {links : Table Endpoint} {ws : List Record} {q out : List Delivery}
    (known : ∀ e ∈ q, covers a d e)
    (closed : ∀ w ∈ ws, ∀ e, Cascade.forward links k w = some e → covers a d e) :
    ∀ e ∈ (Cascade.route links k ws q out).1, covers a d e := by
  induction ws generalizing q out with
  | nil => exact known
  | cons w ws ih =>
    have rest := fun w hw => closed w (List.mem_cons_of_mem _ hw)
    simp only [Cascade.route,List.foldl_cons]
    cases h : Cascade.forward links k w with
    | none => exact ih known rest
    | some e =>
      apply ih (out := out) (q := q ++ [e]) _ rest
      intro x hx
      rcases List.mem_append.mp hx with mem | last
      · exact known _ mem
      · cases List.mem_singleton.mp last; exact closed _ List.mem_cons_self _ h

namespace Valid
variable (h : Valid a b d)
include h

private theorem sameRules : Cascade.rules a = Cascade.rules b := by
  have lag : overdue a = overdue b := by
    funext j x
    simp only [overdue,timers h.left,timers h.right]
  simp only [Cascade.rules,h.finish,h.journal,lag,h.links,h.avoid]

private theorem step {e : Delivery} (hc : fits a d c) (he : covers a d e) :
    ∃ answer, turnAt a c e = .ok answer ∧ turnAt b c e = .ok answer ∧
      answer.after (c.lookup e.1).get! ∈ (summary d e.1).states ∧
      ∀ w ∈ answer.work, ∀ z, Cascade.forward a.links e.1 w = some z → covers a d z := by
  obtain ⟨hk,hi⟩ := of_decide_eq_true he
  obtain ⟨ans,left,right,st,ws⟩ := guarantee
    (List.all_eq_true.mp h.all _ hk) (lookup_fit hc hk) hi
  simp only [turnAt,edits h.left,edits h.right,List.any_nil]
  exact ⟨ans,left,right,st,fun w hw => h.internal _ hk _ (ws w hw)⟩


private def safe (a : Flow.Model) (d : Book) (reply : Cascade.Reply) : Prop :=
  ∀ batch trace, reply = .ok (some batch,trace) → fits a d batch.population[0]!

private theorem done {u : Cascade.Pending} (hc : fits a d u.current) :
    safe a d (Cascade.complete a.avoid u) := by
  intro batch trace eq
  simp only [Cascade.complete,Bind.bind,Except.bind,Pure.pure,Except.pure] at eq
  repeat' first | split at eq | contradiction
  cases eq
  simpa [fixed h.all hc]

private def loop (m : Flow.Model) (expiry : Bool) (u : Cascade.Pending) (n : Nat) :=
  Cascade.run (Cascade.rules m) (turnAt m) false expiry u
    (fun _ => turnAt m u.current u.queue.head!) n

private theorem simulation (expiry : Bool) (n : Nat) (u : Cascade.Pending)
    (hc : fits a d u.current) (hq : ∀ e ∈ u.queue, covers a d e) :
    loop a expiry u n = loop b expiry u n ∧ safe a d (loop a expiry u n) := by
  induction n generalizing u with
  | zero =>
    simp only [loop,Cascade.run,← h.sameRules]
    exact ⟨trivial,h.done hc⟩
  | succ n ih =>
    cases q : u.queue with
    | nil =>
      simp only [loop,Cascade.run,← h.sameRules,q]
      exact ⟨trivial,h.done hc⟩
    | cons e tail =>
      obtain ⟨k,x⟩ := e
      rw [q] at hq
      obtain ⟨ans,left,right,st,ws⟩ := h.step hc (hq _ List.mem_cons_self)
      have rest : ∀ e ∈ tail, covers a d e :=
        fun e he => hq e (List.mem_cons_of_mem _ he)
      simp only [loop,Cascade.run,← h.sameRules,q,show ((k,x)::tail).head! = (k,x) from rfl,
        left,right,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      cases ans with
      | reject reason =>
        refine ⟨rfl,?_⟩
        intro batch trace eq
        simp only [Bool.false_eq_true,ite_false] at eq
        repeat' first | split at eq | cases eq
      | commit t outs =>
        simp only [Bool.false_eq_true,ite_false]
        iterate 5
          split
          · first | exact ⟨rfl,by intro _ _ he; cases he⟩
                  | split <;> exact ⟨rfl,by intro _ _ he; cases he⟩
        simp only [loop,← h.sameRules] at ih
        apply ih
        · exact update hc (k := k) (x := t) st
        · exact routed (ws := outs) (k := k) (out := u.work) rest ws

private theorem proposal {e} (hc : fits a d c) (he : covers a d e) :
    localBatch a c e = localBatch b c e ∧
    ∀ z, localBatch a c e = .ok (some z) → fits a d z.population[0]! := by
  let u : Cascade.Pending := {current := c,queue := [e]}
  have sim := h.simulation (e.2.tag == "after") 256 u hc (by simpa [u] using he)
  change (loop a _ u 256).map Prod.fst = (loop b _ u 256).map Prod.fst ∧
    ∀ z, (loop a _ u 256).map Prod.fst = .ok (some z) → fits a d z.population[0]!
  refine ⟨congrArg (Except.map Prod.fst) sim.1,?_⟩
  intro z eq
  cases hx : loop a (e.2.tag == "after") u 256 with
  | error => simp [hx,Except.map] at eq
  | ok pair =>
    obtain ⟨batch,trace⟩ := pair
    simp [hx,Except.map] at eq
    exact sim.2 z trace (eq ▸ hx)

end Valid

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

private theorem replace (hp : supports a d p) (hc : fits a d c) (i : Nat) :
    supports a d (p.set! i c) := by
  rw [Array.set!_eq_setIfInBounds]
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr ht)
  have size : j < p.size := by simpa using hj
  rw [Array.getElem_setIfInBounds size]
  split
  · exact hc
  · exact List.all_eq_true.mp hp _ (by simp)


namespace Valid
variable (h : Valid a b d)
include h

private theorem deliver {e} (i : Nat) (hc : fits a d c) (he : covers a d e)
    (hp : supports a d p) :
    batch a p i c e = batch b p i c e ∧
    ∀ result, batch a p i c e = .ok result → supports a d (next p result) := by
  obtain ⟨eq,closed⟩ := h.proposal hc he
  constructor
  · simp only [batch,sparse h.left,sparse h.right,Bool.false_and,Bool.false_eq_true,ite_false,
      closedPort,h.finish,
      deliverBatch,eq,Flow.admitted,allowed,h.limits]
  intro result committed
  simp only [batch,sparse h.left,Bool.false_and,Bool.false_eq_true,ite_false,deliverBatch,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at committed
  split at committed
  · cases committed; exact hp
  cases e1 : localBatch a c e with
  | error => simp [e1] at committed
  | ok r =>
    cases r with
    | none => simp [e1] at committed; subst result; exact hp
    | some z =>
      have keep : ∀ t, Flow.admitted a p i e z = .ok (some t) → t = z := by
        intro t ht
        simp only [Flow.admitted,Pure.pure,Except.pure] at ht
        repeat' first | split at ht | contradiction
        all_goals cases ht <;> rfl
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

private theorem same (hp : supports a d p) (x : Input) :
    attempt a p x = attempt b p x ∧ supports a d (attempt a p x).2 := by
  have sub : submit a p x = submit b p x ∧
      ∀ result, submit a p x = .ok result → supports a d (next p result) := by
    rw [request h.left,request h.right,← h.offers]
    split
    · exact ⟨rfl,by intro _ eq; cases eq⟩
    · rename_i hi
      split
      · rename_i mem
        have inRange := Nat.lt_of_not_ge hi
        have hc := List.all_eq_true.mp hp p[x.index]! (by simp [getElem!_pos p x.index inRange])
        exact h.deliver _ hc (h.publicInput _ mem) hp
      · exact ⟨rfl,by intro _ eq; cases eq⟩
  have obs : observe a p x = observe b p x := by
    funext result
    simp only [observe,unlocked h.left,unlocked h.right,Flow.Model.finished,h.finish]
  unfold attempt
  rw [← sub.1,← obs]
  refine ⟨rfl,?_⟩
  cases eq : submit a p x with
  | error => exact hp
  | ok r =>
    dsimp only
    cases observe a p x r with
    | error => exact hp
    | ok => exact sub.2 _ eq

end Valid

theorem sound (ok : check a b d) (hp : supports a d p) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨eq,closed⟩ := (valid ok).same hp x
    simp only [turns,← eq,ih closed]

theorem fresh (ok : check a b d) (n : Nat) : supports a d (initial a n) := by
  apply List.all_eq_true.mpr
  intro t ht
  have mem : t ∈ initial a n := by simpa using ht
  obtain ⟨_,rfl⟩ := Array.mem_replicate.mp mem
  simp only [fits,names,List.map_map,Function.comp_def,decide_true,Bool.true_and,List.all_map,
    List.all_eq_true]
  intro r hr
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (valid ok).all r.1
    (List.mem_map.mpr ⟨r,hr,rfl⟩))).1

theorem fromFresh (ok : check a b d) (n : Nat) (xs : List Input) :
    turns (attempt a) (initial a n) xs = turns (attempt b) (initial b n) xs := by
  have init (m : Flow.Model) :
      initial m n = Array.replicate n ((names m).map fun k => (k,({} : Slot))) := by
    simp [initial,names,Function.comp_def]
  rw [sound ok (fresh ok n),init a,init b,(valid ok).order]

end Fox.Equivalence.Composition
