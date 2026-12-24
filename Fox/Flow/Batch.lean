import Fox.Check
import Fox.Flow.Reduction

namespace Fox.Flow

structure Role where
  program : Program
  origins : Table String
  finish : List String
  deriving Inhabited, Repr

abbrev Endpoint := String × String
abbrev Delivery := String × Record
structure Model where
  roles : Table Role := []
  links : Table Endpoint := []
  accepts : List Endpoint := []
  offers : List Delivery := []
  avoid : List (List Endpoint) := []
  capacities : Table (Nat × List Endpoint) := []
  deriving Repr

structure Slot where
  state : Record := {tag := "fresh"}
  age : Nat := 0
  deriving BEq, Inhabited, DecidableEq, Repr

abbrev Case := Table Slot
abbrev Population := Array Case

def Model.finished (m : Model) (c : Case) :=
  c.all fun (a,s) => (m.roles.lookup a).get!.finish.contains s.state.tag

-- Key tests can only observe equality. Positive literals in offers stay
-- fixed. Negative representatives are scoped to one case, since capacity
-- and all population assertions only inspect tags.
def liveKeys (c : Case) : List Int :=
  (c.flatMap fun (_,s) => s.state.fields.map (fun (_,v) => v.val [])).filter (· < 0)

def fixedKeys (m : Model) : List Int :=
  (m.offers.flatMap fun (_,e) => e.fields.map fun (_,v) => v.val []).filter (0 ≤ ·)

private def normalize (c : Case) : Case :=
  let keys := liveKeys c
  c.map fun (name,s) =>
    let fields := s.state.fields.map fun (k,v) =>
      (k,Expr.num (Key.normalize keys (v.val [])))
    (name,{s with state := {s.state with fields}})

def Representatives (m : Model) :=
  ∀ c arity (payload : List Int), payload.length ≤ arity →
    let fixed := fixedKeys m
    let live := liveKeys c
    let f := Key.represent fixed live payload
    (∀ x ∈ fixed, f x = x) ∧
    (∀ x ∈ live, f x = Key.normalize live x) ∧
    (∀ x ∈ payload, f x ∈ Key.pool fixed live arity) ∧
    (∀ x ∈ fixed ++ live ++ payload, ∀ y ∈ fixed ++ live ++ payload, f x = f y ↔ x = y)

theorem representatives (m : Model) : Representatives m := by
  intro c arity payload width
  exact Key.coverage (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2) width

private def overdue (m : Model) (a : String) (s : Slot) : Nat :=
  let p := (m.roles.lookup a).get!.program
  s.age - ((p.timers.lookup s.state.tag).getD s.age)

-- Ties go to the earlier alias. Only a strictly positive lag can win.
private def selectDue (m : Model) (top : Option String × Nat) (p : String × Slot) :=
  let lag := overdue m p.1 p.2
  if lag > top.2 then (some p.1,lag) else top

def firstDue (m : Model) (c : Case) : Option String :=
  (c.foldl (selectDue m) (none,0)).1

-- One offset per distinct expiry. Keep every alias in the case itself:
-- firstDue still breaks ties in declaration order.
def deadlines (m : Model) (c : Case) : List Nat :=
  (c.filterMap fun (a,s) =>
    ((m.roles.lookup a).get!.program.timers.lookup s.state.tag).map (fun d => d+1-s.age)).eraseDups

-- A role starts fresh (which cannot have a timer). Only an external
-- inlet or a link into the role can deliver its first event.
def driven (m : Model) (a : String) : Bool :=
  m.accepts.any (·.1 == a) || m.offers.any (·.1 == a) || m.links.any (·.2.1 == a)

def timedRoles (m : Model) :=
  m.roles.filter fun (a,r) => !r.program.timers.isEmpty && driven m a

def portMayCommit (m : Model) (c : Case) (ep : Endpoint) : Bool :=
  let p := (m.roles.lookup ep.1).get!.program
  match p.route (c.lookup ep.1).get!.state.tag ep.2 with
  | .ok r => r.rules.any VC.commits
  | .error _ => true

def ordinaryMayCommit (m : Model) (c : Case) :=
  m.accepts.any (portMayCommit m c) ||
  m.offers.any (fun e => portMayCommit m c (e.1,e.2.tag))

-- Before a shared expiry a refusal leaves the whole case unchanged.
-- Retain all ages when another input could start or reset a clock.
def singleClock (m : Model) (c : Case) (ds : List Nat) :=
  ((timedRoles m).length == 1 || !ordinaryMayCommit m c) && ds.length == 1

def ClockCoverage (m : Model) :=
  ∀ c dt, let ds := deadlines m c
          let single := singleClock m c ds
          ∃ t ∈ Clock.offsets single ds,
            (∀ d ∈ ds, (d ≤ t ↔ d ≤ dt) ∧ (single = false → dt < d → t = dt)) ∧
            (∀ a ∈ ds, ∀ b ∈ ds, (t+1-a < t+1-b ↔ dt+1-a < dt+1-b) ∧
              (t+1-a = t+1-b ↔ dt+1-a = dt+1-b))

theorem clockCoverage (m : Model) : ClockCoverage m := by
  intro c dt
  have one : singleClock m c (deadlines m c) → (deadlines m c).length ≤ 1 := by
    simp only [singleClock,Bool.and_eq_true,beq_iff_eq]
    exact fun h => Nat.le_of_eq h.2
  exact ⟨_,Clock.sampled _ _ dt,fun _ hd => Clock.status one dt hd,
    fun _ ha _ hb => Clock.priority one dt ha hb⟩

private def allowed (m : Model) (pop : Population) : Bool :=
  m.capacities.all fun (_,limit,members) =>
    (pop.toList.map fun c => c.countP fun (a,s) => members.contains (a,s.state.tag)).sum ≤ limit

structure Batch where
  population : Population
  work : List Delivery
  deriving BEq, Inhabited

private def deliverBatch (m : Model) (pop : Population) (i : Nat) (sampled : Case) (input : Delivery) :
    Check (Option Batch) := do
  let expiry := input.2.tag == "after"
  let mut c := sampled
  let mut queue := [input]
  let mut work := []
  let mut seen := #[]
  for _ in [:256] do
    if queue.isEmpty then break
    if seen.contains (c,queue) then throw "infinite internal cascade"
    let external := seen.isEmpty && !expiry
    seen := seen.push (c,queue)
    let (a,e) := queue.head!
    queue := queue.tail!
    let r := (m.roles.lookup a).get!
    let s := (c.lookup a).get!
    if r.finish.contains s.state.tag then
      if external then return none
      throw s!"internal delivery {a}.{e.tag} to finished participant"
    if e.tag != "after" && overdue m a s > 0 then throw s!"delivery to overdue participant {a}"
    match ← decideStep r.program s.state e with
    | .reject reason =>
      if external then return none
      throw s!"internal refusal {a}.{e.tag} {reason}"
    | .commit t ws =>
      let slot : Slot := ⟨t,if t.tag == s.state.tag then s.age else 0⟩
      c := c.map fun (k,v) => (k,if k == a then slot else v)
      for w in ws do
        if let some (dest,tag) := m.links.lookup (a ++ "." ++ w.tag) then
          queue := queue ++ [(dest,{w with tag})]
        else work := work ++ [(a,w)]
  unless queue.isEmpty do throw s!"inconclusive: internal batch budget, 256 deliveries, {queue.length} still pending"
  for forbidden in m.avoid do
    if forbidden.all (fun (a,tag) => (c.lookup a).get!.state.tag == tag) then
      throw s!"forbidden combination {repr forbidden}"
  let next := pop.set! i (normalize c)
  if !allowed m next then
    if expiry then throw "capacity blocks expiry"
    return none
  return some ⟨next,work⟩

-- The initial queue item is external unless it is an expiry. A finish
-- refuses that input independently of the payload. Linked work still goes
-- through deliverBatch, where delivery to a finish is an error.
def closedPort (m : Model) (c : Case) (ep : Endpoint) : Bool :=
  ep.2 != "after" && (m.roles.lookup ep.1).get!.finish.contains (c.lookup ep.1).get!.state.tag

def batch (m : Model) (pop : Population) (i : Nat) (c : Case) (e : Delivery) :
    Check (Option Batch) :=
  if closedPort m c (e.1,e.2.tag) then .ok none else deliverBatch m pop i c e

def initial (m : Model) (size : Nat) : Population :=
  Array.replicate size (m.roles.map fun (a,_) => (a,{}))

namespace Host

private def tick (m : Model) (dt : Nat) (p : String × Slot) :=
  let r := (m.roles.lookup p.1).get!.program
  if (r.timers.lookup p.2.state.tag).isSome then (p.1,{p.2 with age := p.2.age + dt}) else p

def advance (m : Model) (c : Case) (dt : Nat) : Case := c.map (tick m dt)

def atDelay (m : Model) (c : Case) (dt : Nat) :=
  let ds := deadlines m c
  advance m c (Clock.representative (singleClock m c ds) ds dt)

-- Sampling can change ages, but it never reopens a finished role.
theorem closedPort_delay (m : Model) (c : Case) (dt : Nat) (ep : Endpoint) :
    closedPort m (atDelay m c dt) ep = closedPort m c ep := by
  suffices ∀ d, closedPort m (advance m c d) ep = closedPort m c ep from this _
  intro d
  induction c with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨name,slot⟩ := p
    simp only [advance,List.map_cons,closedPort] at ih ⊢
    rw [tick]
    dsimp only
    split <;> simp only [List.lookup_cons] <;> split <;> first | rfl | exact ih

-- Raw lags are obtained from sampled lags by adding the same constant
-- to every positive value. A zero lag is still zero.
private def shift (k x : Nat) := if x = 0 then 0 else x+k

private theorem lag (m : Model) (c : Case) (dt : Nat) (p : String × Slot) (hp : p ∈ c) :
    let ds := deadlines m c
    let t := Clock.representative (singleClock m c ds) ds dt
    overdue m p.1 (tick m dt p).2 = shift (dt-t) (overdue m p.1 (tick m t p).2) := by
  let ds := deadlines m c
  let t := Clock.representative (singleClock m c ds) ds dt
  have le : t ≤ dt := by unfold t Clock.representative; split <;> omega
  have one : singleClock m c ds → ds.length ≤ 1 := by
    simp only [singleClock,Bool.and_eq_true,beq_iff_eq]
    exact fun h => Nat.le_of_eq h.2
  cases timer : (m.roles.lookup p.1).get!.program.timers.lookup p.2.state.tag with
  | none => simp [overdue,tick,timer,shift]
  | some d =>
    have mem : d+1-p.2.age ∈ ds :=
      List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨p,hp,by simp [timer]⟩)
    have status : d+1-p.2.age ≤ t ↔ d+1-p.2.age ≤ dt := (Clock.status one dt mem).1
    change overdue m p.1 (tick m dt p).2 = shift (dt-t) (overdue m p.1 (tick m t p).2)
    simp [overdue,tick,timer,shift]
    split <;> omega

theorem firstDue_delay (m : Model) (c : Case) (dt : Nat) :
    firstDue m (advance m c dt) = firstDue m (atDelay m c dt) := by
  let t := Clock.representative (singleClock m c (deadlines m c)) (deadlines m c) dt
  let bump (top : Option String × Nat) := (top.1,shift (dt-t) top.2)
  have update (top) (p : String × Slot) (hp : p ∈ c) :
      selectDue m (bump top) (tick m dt p) = bump (selectDue m top (tick m t p)) := by
    have eq : overdue m p.1 (tick m dt p).2 =
        shift (dt-t) (overdue m p.1 (tick m t p).2) := lag m c dt p hp
    have mono (a b) : shift (dt-t) a > shift (dt-t) b ↔ a > b := by
      unfold shift
      split <;> split <;> omega
    have name (d) : (tick m d p).1 = p.1 := by simp only [tick]; split <;> rfl
    simp only [selectDue,name,bump,eq,mono]
    split <;> rfl
  have fold (parts : Case) (sub : parts ⊆ c) (top) :
      (advance m parts dt).foldl (selectDue m) (bump top) =
        bump ((advance m parts t).foldl (selectDue m) top) := by
    induction parts generalizing top with
    | nil => rfl
    | cons p xs ih =>
      simp only [advance,List.map_cons,List.foldl_cons]
      rw [update top p (sub List.mem_cons_self)]
      exact ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) _
  have h := congrArg Prod.fst (fold c (fun _ hx => hx) (none,0))
  exact h

end Host
end Fox.Flow
