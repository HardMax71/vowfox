import Fox.Equivalence.Symbolic
import Fox.Equivalence.Bound

/- A sufficient check for different linked programmes. Compare the data the
   scheduler reads and the full result of each participant, including errors.
   This avoids bounding elapsed time or enumerating concrete populations. -/
namespace Fox.Equivalence.Timed
open Flow Portable.Linked

-- The scheduler examines potential commits before evaluating any guard.
private def potential (p : Program) :=
  p.routes.map fun r => ((r.state,r.event),r.rules.any VC.commits)

def role (r t : Role) :=
  decide (r.finish = t.finish ∧ r.journal = t.journal ∧ r.origins = t.origins ∧
    r.program.toSchemaSet = t.program.toSchemaSet ∧ r.program.invs = t.program.invs ∧
    r.program.timers = t.program.timers ∧ potential r.program = potential t.program) &&
  Symbolic.paired r.program.routes t.program.routes

def participants : Table Role → Table Role → Bool
  | [],[] => true
  | (x,r)::xs,(y,t)::ys => decide (x = y) && role r t && participants xs ys
  | _,_ => false

private def clocks (m : Flow.Model) :=
  (timedRoles m).map fun (a,r) => (a,r.program.timers,startsOnce r)

def check (a b : Flow.Model) :=
  decide (a.links = b.links ∧ a.accepts = b.accepts ∧ a.offers = b.offers ∧
    a.edits = b.edits ∧ a.avoid = b.avoid ∧ a.capacities = b.capacities ∧ clocks a = clocks b) &&
  participants a.roles b.roles

def erase (m : Flow.Model) : Flow.Model :=
  {m with roles := m.roles.map fun (name,r) =>
    (name,{r with program := {r.program with annotations := []}})}

theorem erasure (m : Flow.Model) : check m (erase m) := by
  have same : clocks (erase m) = clocks m := by
    simp [clocks,timedRoles,erase,List.filter_map,Function.comp_def,driven,startsOnce]
  have rs : participants m.roles (erase m).roles := by
    unfold erase
    induction m.roles with
    | nil => rfl
    | cons h xs ih =>
      obtain ⟨k,r⟩ := h
      simp only [List.map_cons,participants,role,potential,Symbolic.paired_self] at *
      simp [ih]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl,rfl,same.symm⟩,rs⟩

private theorem corresponding {rs ts} (ok : participants rs ts) (k : String) :
    role (rs.lookup k).get! (ts.lookup k).get! := by
  induction rs generalizing ts with
  | nil =>
    cases ts with
    | nil =>
      simp [role,Symbolic.paired_self]
    | cons => contradiction
  | cons h rs ih =>
    obtain ⟨x,r⟩ := h
    match ts with
    | [] => contradiction
    | (y,t)::ts =>
      simp only [participants,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,hr⟩,rest⟩ := ok
      simp only [List.lookup_cons]
      split
      · exact hr
      · exact ih rest

variable {a b : Flow.Model}

theorem fresh (ok : check a b) (n : Nat) : initial a n = initial b n := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  unfold initial
  generalize a.roles = xs, b.roles = ys at *
  congr 1
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [participants,Bool.and_eq_true,decide_eq_true_eq] at h
      simp only [List.map_cons,h.1.1,ih ys h.2]

private theorem may (m : Flow.Model) (c : Case) (ep : Endpoint) :
    portMayCommit m c ep =
      (((potential (m.roles.lookup ep.1).get!.program).find? fun z =>
        z.1.1 == (c.lookup ep.1).get!.state.tag && z.1.2 == ep.2).map Prod.snd).getD true := by
  simp only [portMayCommit,Program.route,potential,List.find?_map,Function.comp_def]
  cases (m.roles.lookup ep.1).get!.program.routes.find? (fun r =>
    r.state == (c.lookup ep.1).get!.state.tag && r.event == ep.2) <;> rfl

private def plan (xs : List (String × Table Nat × Bool)) (c : Case) (quiet : Bool) : Clock.Plan :=
  if xs.length ≤ 1 || quiet then some []
  else if xs.length == 2 && xs.all (·.2.2) then
    some ((xs.flatMap fun (k,ts,_) =>
      if (c.lookup k).get!.state.tag == "fresh" then ts.map (·.2 + 1) else []).eraseDups)
  else none

private theorem plan_eq (m : Flow.Model) (c : Case) :
    clockPlan m c = plan (clocks m) c (!ordinaryMayCommit m c && (deadlines m c).length ≤ 1) := by
  simp only [clockPlan,clocks,plan,List.length_map,List.all_map,List.flatMap_map,Function.comp_def]

private theorem density (m : Flow.Model) :
    Zone.dense m = (decide ((clocks m).length > 1) &&
      !((clocks m).length == 2 && (clocks m).all (·.2.2))) := by
  simp only [Zone.dense,clocks,List.length_map,List.all_map,Function.comp_def]

private theorem slot {r t : Role} (hr : role r t) (s : Slot) (undo : Bool) (e : Record) :
    s.turn r undo e = s.turn t undo e := by
  obtain ⟨data,rs⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨_,j,_,_,inv,_⟩ := of_decide_eq_true data
  have act := Symbolic.decisions rs
  have same (spec : Journal.Spec) (cmd : Journal.Command) :
      s.journalPost r.program spec cmd = s.journalPost t.program spec cmd := by
    have execute : Journal.execute r.program spec s.book "next" cmd =
        Journal.execute t.program spec s.book "next" cmd := by
      cases cmd <;> simp only [Journal.execute,act]
    simp only [Slot.journalPost,Journal.submit,execute,Program.inv,inv]
    rfl
  simp only [Slot.turn,j,same,act,Symbolic.undoFlag rs]

-- Prove the scheduling and batch equalities separately. In particular
-- both the concrete and sampled delays have to transfer.
private structure Common (a b : Flow.Model) : Prop where
  links : a.links = b.links
  accepts : a.accepts = b.accepts
  offers : a.offers = b.offers
  edits : a.edits = b.edits
  avoid : a.avoid = b.avoid
  capacities : a.capacities = b.capacities
  clocksEq : clocks a = clocks b
  member : ∀ k, role (a.roles.lookup k).get! (b.roles.lookup k).get!

private theorem common (ok : check a b) : Common a b := by
  obtain ⟨info,rs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,c,o,e,v,k,t⟩ := of_decide_eq_true info
  exact ⟨l,c,o,e,v,k,t,corresponding rs⟩

namespace Common
variable (h : Common a b)
include h

private theorem finish (k : String) :
    (a.roles.lookup k).get!.finish = (b.roles.lookup k).get!.finish :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (h.member k)).1).1

private theorem journal (k : String) :
    (a.roles.lookup k).get!.journal = (b.roles.lookup k).get!.journal :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (h.member k)).1).2.1

private theorem timers (k : String) :
    (a.roles.lookup k).get!.program.timers = (b.roles.lookup k).get!.program.timers :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (h.member k)).1).2.2.2.2.2.1

private theorem commits (c : Case) : ordinaryMayCommit a c = ordinaryMayCommit b c := by
  have eq : portMayCommit a c = portMayCommit b c := by
    funext ep
    have tables := (of_decide_eq_true (Bool.and_eq_true_iff.mp (h.member ep.1)).1).2.2.2.2.2.2
    simp only [may,tables]
  simp only [ordinaryMayCommit,h.accepts,h.offers,h.edits,eq]

private theorem due : firstDue a = firstDue b := by
  funext c
  have same : selectDue a = selectDue b := by
    funext acc p
    simp only [selectDue,overdue,h.timers]
    rfl
  simp only [firstDue,same]

private theorem advance : Host.advance a = Host.advance b := by
  funext c d
  have same : Host.tick a d = Host.tick b d := by
    funext p
    simp only [Host.tick,h.timers]
  simp only [Host.advance,same]

private theorem sample : Host.atDelay a = Host.atDelay b := by
  funext c d
  simp only [Host.atDelay,h.advance,plan_eq,h.clocksEq,h.commits,deadlines,h.timers]
  rfl

private theorem schema (ep : Endpoint) : Host.schema a ep = Host.schema b ep := by
  have eq := (of_decide_eq_true (Bool.and_eq_true_iff.mp (h.member ep.1)).1).2.2.2.1
  simp only [Host.schema,eq]

private theorem inputs (c : Case) : offered a c = offered b c := by
  have same (e : Edit) (s : Slot) :
      e.inputs (a.roles.lookup e.role).get! s = e.inputs (b.roles.lookup e.role).get! s := by
    simp only [Edit.inputs,h.journal]
  simp only [offered,h.offers,h.edits,same]

private theorem elapsed (x y : Case) : Host.elapsed a x y = Host.elapsed b x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons p xs ih =>
    cases y with
    | nil => rfl
    | cons => simp only [Host.elapsed,period,h.timers,ih]; rfl

private theorem admission (p : Population) (x : Input) :
    Host.permits a p (Host.lock a p) (representative a p x) =
    Host.permits b p (Host.lock b p) (representative b p x) := by
  have incoming : Host.incoming a = Host.incoming b := by
    funext c e
    apply Bool.eq_iff_iff.mpr
    simp only [Host.incoming_iff,Host.Incoming,h.inputs,h.accepts,h.schema,Host.message,fixedKeys,h.offers]
  have rep : representative a p x = representative b p x := by
    simp only [representative,h.accepts,h.schema,h.sample,Host.message,fixedKeys,h.offers]
  simp only [Host.permits,rep,h.elapsed,h.sample,Host.lock,h.due,incoming]


private theorem turn : turnAt a = turnAt b := by
  funext c e
  unfold turnAt
  rw [h.edits]
  exact slot (h.member e.1) _ _ _

private theorem localStep : localBatch a = localBatch b := by
  funext c e
  have lag : overdue a = overdue b := by funext k s; simp only [overdue,h.timers]
  simp only [localBatch,cascade,cascadeWithTrace,Cascade.rules,h.turn,h.finish,h.journal,
    lag,h.links,h.avoid]

private theorem permission : Flow.admitted a = Flow.admitted b := by
  funext p i e result
  simp only [Flow.admitted,allowed,h.capacities]

private theorem closed : closedPort a = closedPort b := by
  funext c ep
  simp only [closedPort,h.finish]

private theorem perform : batch a = batch b := by
  have direct : deliverBatch a = deliverBatch b := by
    funext p i c e
    simp only [deliverBatch,h.localStep,h.permission]
  have dec : Flow.decision a = Flow.decision b := by
    funext p i e
    simp only [Flow.decision,h.capacities,h.closed,h.localStep,h.permission]
  have same : Zone.dense a = Zone.dense b := by rw [density,density,h.clocksEq]
  funext p i c e
  simp only [batch,h.closed,same,h.due,direct,dec,onTime,watched,period,h.timers,
    applyBatch,stamp,retained]
  rfl

private theorem submitted : submit a = submit b := by
  have lock : Host.lock a = Host.lock b := by funext p; simp only [Host.lock,h.due]
  funext p x
  simp only [submit,h.admission p x,h.advance,h.perform]
  rw [lock]

private theorem observed : Portable.Linked.observe a = Portable.Linked.observe b := by
  funext p x result
  simp only [Portable.Linked.observe,Host.lock,h.due,Flow.Model.finished,h.finish]

end Common

theorem scheduling (ok : check a b) (p : Population) :
    Host.lock a p = Host.lock b p ∧ ∀ c d, Host.advance a c d = Host.advance b c d ∧
      firstDue a (Host.advance a c d) = firstDue b (Host.advance b c d) := by
  have h := common ok
  simp only [Host.lock,h.due,h.advance,and_self,forall_const]

theorem attempt_eq (ok : check a b) : attempt a = attempt b := by
  have h := common ok
  funext p x
  simp only [attempt,h.submitted,h.observed]

theorem wake (ok : check a b) (name : String) (s : Slot) :
    wakeIn a name s = wakeIn b name s := by
  simp only [wakeIn,(common ok).timers]

theorem sound (ok : check a b) (p : Population) (xs : List Input) :
    turns (attempt a) p xs = turns (attempt b) p xs := by rw [attempt_eq ok]

theorem fromFresh (ok : check a b) (n : Nat) (xs : List Input) :
    turns (attempt a) (initial a n) xs = turns (attempt b) (initial b n) xs := by
  rw [fresh ok,sound ok]

theorem erase_sound (m : Flow.Model) (p : Population) (xs : List Input) :
    turns (attempt m) p xs = turns (attempt (erase m)) p xs :=
  sound (erasure m) p xs

end Fox.Equivalence.Timed
