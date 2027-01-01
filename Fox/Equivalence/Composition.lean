import Fox.Equivalence.Delivery
import Fox.Equivalence.Locality

/- A child guarantee only mentions two local decision procedures. The
   parent must justify every assumption, including deliveries created
   inside a cascade. No population graph occurs in the certificate. -/
namespace Fox.Equivalence.Composition
open Flow Portable.Linked

local instance : BEq Slot := instBEqOfDecidableEq
local instance : BEq Record := instBEqOfDecidableEq

abbrev Book := Table Summary

def summary (d : Book) (k : String) := (d.lookup k).getD {}

def coversBlock (m : Flow.Model) (d : Book) (q : List Delivery) :=
  q.all (fun e => decide (e.1 ∈ names m)) &&
    (names m).all fun k => decide (project k q = [] ∨ project k q ∈ (summary d k).inputs)

def covers (m : Flow.Model) (d : Book) (e : Delivery) := coversBlock m d [e]

-- Nothing about the caller is assumed by the individual child checks.
def children (a b : Flow.Model) (d : Book) :=
  (names a).all fun k => child (a.roles.lookup k).get! (b.roles.lookup k).get! (summary d k)

def parent (a b : Flow.Model) (d : Book) :=
  context a b && a.offers.all (covers a d) &&
  (names a).all fun k =>
    (summary d k).outputs.all fun ws =>
      coversBlock a d (forward a.links k ws)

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

theorem normalize_concrete (hc : ∀ z ∈ c, concrete z.2) : Flow.normalize c = c := by
  apply (List.map_congr_left (g := id) ?_).trans (List.map_id c)
  rintro ⟨k,s⟩ mem
  have hx := hc (k,s) mem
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


private theorem fixed (ok : children a b d) (hc : fits a d c) :
    Flow.normalize c = c := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  apply normalize_concrete
  rintro ⟨k,s⟩ mem
  have hk : k ∈ names a := hc.1 ▸ List.mem_map.mpr ⟨(k,s),mem,rfl⟩
  have localOk := List.all_eq_true.mp ok k hk
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp localOk).2 s (hc.2 (k,s) mem))).1

private structure Valid (a b : Flow.Model) (d : Book) : Prop extends Context a b where
  publicInput : ∀ e ∈ a.offers, covers a d e
  internal : ∀ k ∈ names a, ∀ ws ∈ (summary d k).outputs,
    coversBlock a d (forward a.links k ws)
  all : children a b d

private theorem valid (ok : check a b d) : Valid a b d := by
  obtain ⟨parentOk,all⟩ := Bool.and_eq_true_iff.mp ok
  simp only [parent,Bool.and_eq_true,List.all_eq_true] at parentOk
  exact ⟨shared parentOk.1.1,parentOk.1.2,parentOk.2,all⟩

-- During a cascade, a transient slot need only handle the suffix
-- already on its queue. At rest every slot is a saved boundary state.
private structure Pending (a b : Flow.Model) (d : Book) (c : Case) (q : List Delivery) : Prop where
  order : c.map Prod.fst = names a
  known : ∀ e ∈ q, e.1 ∈ names a
  ready : ∀ z ∈ c, reads (a.roles.lookup z.1).get! (b.roles.lookup z.1).get!
    (summary d z.1) z.2 (project z.1 q)

private theorem rest : Pending a b d c [] ↔ fits a d c := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h
    exact ⟨h.order,fun z hz => by simpa [project,reads] using h.ready z hz⟩
  · rintro ⟨order,slots⟩
    exact ⟨order,by simp,fun z hz => by simpa [project,reads] using slots z hz⟩

namespace Valid
variable (h : Valid a b d)
include h

private theorem extend {q more} (hc : Pending a b d c q) (ok : coversBlock a d more) :
    Pending a b d c (q ++ more) := by
  simp only [coversBlock,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨hc.order,?_,?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hc.known e) (ok.1 e)
  intro z hz
  have hk : z.1 ∈ names a := hc.order ▸ List.mem_map.mpr ⟨z,hz,rfl⟩
  rw [project_append]
  exact append (List.all_eq_true.mp h.all _ hk) (hc.ready z hz) (ok.2 _ hk)

private theorem step {e : Record} {tail : List Delivery} (hc : Pending a b d c ((k,e)::tail)) :
    ∃ answer, turnAt a c (k,e) = .ok answer ∧ turnAt b c (k,e) = .ok answer ∧
      ∀ t ws, answer = .commit t ws → ∀ out,
        Pending a b d (c.map fun (j,v) => (j,if j == k then t else v))
          (Cascade.route a.links k ws tail out).1 := by
  have hk : k ∈ names a := hc.known _ List.mem_cons_self
  have ready := hc.ready _ (lookup_mem (hc.order.symm ▸ hk : k ∈ c.map Prod.fst))
  simp [project] at ready
  obtain ⟨ans,left,right,step⟩ := head ready
  simp only [turnAt,edits h.left,edits h.right,List.any_nil]
  refine ⟨ans,left,right,?_⟩
  intro t ws eq out
  obtain ⟨mem,rest⟩ := step t ws eq
  rw [fifo]
  apply h.extend _ (h.internal k hk ws mem)
  refine ⟨?_,fun e he => hc.known e (List.mem_cons_of_mem _ he),?_⟩
  · simpa only [List.map_map,Function.comp_def] using hc.order
  intro z hz
  obtain ⟨⟨j,v⟩,old,rfl⟩ := List.mem_map.mp hz
  by_cases eq : j = k
  · subst j; simpa [project] using rest
  · simpa [project,eq,Ne.symm eq] using hc.ready (j,v) old

end Valid

-- Different local checks justify the same execution. They must cover the
-- initial queue, match every turn including its ordered work, and establish
-- the case invariant again when the real cascade drains.
structure Agreement (a b : Flow.Model) (P : Case → Bool) (R : Case → List Delivery → Prop) : Prop
    extends Context a b where
  start : ∀ {c e}, P c → e ∈ a.offers → R c [e]
  step : ∀ {c k e tail}, R c ((k,e)::tail) →
    ∃ answer, turnAt a c (k,e) = .ok answer ∧ turnAt b c (k,e) = .ok answer ∧
      ∀ t ws, answer = .commit t ws → ∀ out,
        R (c.map fun (j,v) => (j,if j == k then t else v))
          (Cascade.route a.links k ws tail out).1
  rest : ∀ {c}, R c [] → P (Flow.normalize c)

namespace Agreement
variable {P : Case → Bool} {R : Case → List Delivery → Prop} (h : Agreement a b P R)
include h

private theorem sameRules : Cascade.rules a = Cascade.rules b := by
  have lag : overdue a = overdue b := by
    funext j x
    simp only [overdue,timers h.left,timers h.right]
  simp only [Cascade.rules,h.finish,h.journal,lag,h.links,h.avoid]

private def safe (P : Case → Bool) (reply : Cascade.Reply) : Prop :=
  ∀ batch trace, reply = .ok (some batch,trace) → P batch.population[0]!

private theorem done {u : Cascade.Pending} (hc : R u.current u.queue) :
    safe P (Cascade.complete a.avoid u) := by
  intro batch trace eq
  simp only [Cascade.complete,Bind.bind,Except.bind,Pure.pure,Except.pure] at eq
  repeat' first | split at eq | contradiction
  cases eq
  have empty : u.queue = [] := List.isEmpty_iff.mp (by assumption)
  rw [empty] at hc
  exact h.rest hc

private def loop (m : Flow.Model) (expiry : Bool) (u : Cascade.Pending) (n : Nat) :=
  Cascade.run (Cascade.rules m) (turnAt m) false expiry u
    (fun _ => turnAt m u.current u.queue.head!) n

private def agrees (P : Case → Bool) (x y : Cascade.Reply) := x = y ∧ safe P x

-- Both runs test the same guard. Prove agreement on each possible
-- result without splitting the surrounding cascade or the induction hypothesis.
omit h in
private theorem branches {guard : Prop} [Decidable guard] {x y u v : Cascade.Reply}
    (yes : agrees P x u) (no : agrees P y v) :
    agrees P (if guard then x else y) (if guard then u else v) := by
  split <;> assumption

private theorem simulation (expiry : Bool) (n : Nat) (u : Cascade.Pending)
    (hc : R u.current u.queue) :
    loop a expiry u n = loop b expiry u n ∧ safe P (loop a expiry u n) := by
  change agrees P (loop a expiry u n) (loop b expiry u n)
  induction n generalizing u with
  | zero =>
    simp only [loop,Cascade.run,← h.sameRules]
    exact ⟨rfl,h.done hc⟩
  | succ n ih =>
    cases q : u.queue with
    | nil =>
      simp only [loop,Cascade.run,← h.sameRules,q]
      exact ⟨rfl,h.done hc⟩
    | cons e tail =>
      obtain ⟨k,x⟩ := e
      have pending := hc
      rw [q] at pending
      obtain ⟨ans,left,right,step⟩ := h.step pending
      simp only [loop,Cascade.run,← h.sameRules,q,show ((k,x)::tail).head! = (k,x) from rfl,
        left,right,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      cases ans <;> simp only [Bool.false_eq_true,ite_false]
      all_goals
        repeat' first
          | apply branches
          | refine ⟨rfl,?_⟩; intro _ _ he; cases he
      rename_i t outs
      simp only [loop,← h.sameRules] at ih
      exact ih _ (step t outs rfl u.work)

private theorem proposal {e} (hc : P c) (he : e ∈ a.offers) :
    localBatch a c e = localBatch b c e ∧
    ∀ z, localBatch a c e = .ok (some z) → P z.population[0]! := by
  let u : Cascade.Pending := {current := c,queue := [e]}
  have sim := h.simulation (e.2.tag == "after") 256 u (h.start hc he)
  change (loop a _ u 256).map Prod.fst = (loop b _ u 256).map Prod.fst ∧
    ∀ z, (loop a _ u 256).map Prod.fst = .ok (some z) → P z.population[0]!
  refine ⟨congrArg (Except.map Prod.fst) sim.1,?_⟩
  intro z eq
  cases hx : loop a (e.2.tag == "after") u 256 with
  | error => simp [hx,Except.map] at eq
  | ok pair =>
    obtain ⟨batch,trace⟩ := pair
    simp [hx,Except.map] at eq
    exact sim.2 z trace (eq ▸ hx)

theorem stable : Stable a b P :=
  ⟨h.toContext,fun hc he => ofRaw h.toContext (h.proposal hc he)⟩

end Agreement

theorem locality (ok : check a b d) : Local a b (fits a d) := by
  have h := valid ok
  have agreement : Agreement a b (fits a d) (Pending a b d) := by
    refine ⟨h.toContext,fun hc he => h.extend (rest.mpr hc) (h.publicInput _ he),h.step,?_⟩
    intro t hp
    have saved := rest.mp hp
    rwa [fixed h.all saved]
  refine ⟨agreement.stable,?_⟩
  simp only [blank,fits,names,List.map_map,Function.comp_def,decide_true,Bool.true_and,List.all_map,
    List.all_eq_true]
  intro r hr
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.all r.1
    (List.mem_map.mpr ⟨r,hr,rfl⟩))).1

theorem sound (ok : check a b d) (hp : supports a d p) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs := (locality ok).sound hp xs

theorem fresh (ok : check a b d) (n : Nat) : supports a d (initial a n) :=
  (locality ok).fresh n

theorem fromFresh (ok : check a b d) (n : Nat) (xs : List Input) :
    turns (attempt a) (initial a n) xs = turns (attempt b) (initial b n) xs :=
  (locality ok).fromFresh n xs

end Fox.Equivalence.Composition
