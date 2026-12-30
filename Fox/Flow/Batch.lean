import Fox.Flow.Participant
import Fox.Flow.Reduction

namespace Fox.Flow

abbrev Endpoint := String × String
abbrev Delivery := String × Record
structure Model where
  roles : Table Role := []
  links : Table Endpoint := []
  accepts : List Endpoint := []
  offers : List Delivery := []
  edits : List Edit := []
  avoid : List (List Endpoint) := []
  capacities : Table (Nat × List Endpoint) := []
  deriving Repr

abbrev Case := Table Slot
abbrev Population := Array Case

def Model.finished (m : Model) (c : Case) :=
  c.all fun (a,s) => (m.roles.lookup a).get!.finish.contains s.state.tag

-- Key tests can only observe equality. Positive literals in offers stay
-- fixed. Negative representatives are scoped to one case, since capacity
-- and all population assertions only inspect tags.
def liveKeys (c : Case) : List Int :=
  (c.flatMap fun (_,s) => (s.state :: s.stack).flatMap fun r =>
    r.fields.map (fun (_,v) => v.val [])).filter (· < 0)

def fixedKeys (m : Model) : List Int :=
  (m.offers.flatMap fun (_,e) => e.fields.map fun (_,v) => v.val []).filter (0 ≤ ·)

def normalize (c : Case) : Case :=
  let keys := liveKeys c
  let rename := fun (r : Record) =>
    {r with fields := r.fields.map fun (k,v) => (k,Expr.num (Key.normalize keys (v.val [])))}
  c.map fun (name,s) =>
    (name,{s with state := rename s.state,stack := s.stack.map rename})

def offered (m : Model) (c : Case) :=
  m.offers ++ (m.edits.flatMap fun e =>
    (e.inputs (m.roles.lookup e.role).get! (c.lookup e.role).get!).map (e.role,·))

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

def overdue (m : Model) (a : String) (s : Slot) : Nat :=
  let p := (m.roles.lookup a).get!.program
  s.age - ((p.timers.lookup s.state.tag).getD s.age)

-- Ties go to the earlier alias. Only a strictly positive lag can win.
def selectDue (m : Model) (top : Option String × Nat) (p : String × Slot) :=
  let lag := overdue m p.1 p.2
  if lag > top.2 then (some p.1,lag) else top

def firstDue (m : Model) (c : Case) : Option String :=
  (c.foldl (selectDue m) (none,0)).1

-- One offset per distinct expiry. Keep every alias in the case itself:
-- firstDue still breaks ties in declaration order.
-- Unpack the age before doing arithmetic. Otherwise a symbolic amount
-- in the same slot can force kernel reduction one millisecond at a time.
def deadlines (m : Model) (c : Case) : List Nat :=
  (c.filterMap fun (a,⟨⟨tag,_⟩,age,_,_⟩) =>
    ((m.roles.lookup a).get!.program.timers.lookup tag).map (fun d => d+1-age)).eraseDups

-- A role starts fresh (which cannot have a timer). Only an external
-- inlet or a link into the role can deliver its first event.
def driven (m : Model) (a : String) : Bool :=
  m.accepts.any (·.1 == a) || m.offers.any (·.1 == a) ||
    m.edits.any (·.role == a) || m.links.any (·.2.1 == a)

def timedRoles (m : Model) :=
  m.roles.filter fun (a,r) => !r.program.timers.isEmpty && driven m a

def portMayCommit (m : Model) (c : Case) (ep : Endpoint) : Bool :=
  let p := (m.roles.lookup ep.1).get!.program
  match p.route (c.lookup ep.1).get!.state.tag ep.2 with
  | .ok r => r.rules.any VC.commits
  | .error _ => true

def ordinaryMayCommit (m : Model) (c : Case) :=
  m.accepts.any (portMayCommit m c) ||
  m.offers.any (fun e => portMayCommit m c (e.1,e.2.tag)) || !m.edits.isEmpty

-- A timer can start just once if every entry from a different stage
-- comes from fresh. Staying in the same stage preserves its age.
def startsOnce (r : Role) :=
  r.program.routes.all fun route => route.state == "fresh" || route.rules.all fun b =>
    match b.result with
    | .reject _ => true
    | .commit t _ => t.tag == route.state || (r.program.timers.lookup t.tag).isNone

def clockPlan (m : Model) (c : Case) : Clock.Plan :=
  let roles := timedRoles m
  if roles.length ≤ 1 || (!ordinaryMayCommit m c && (deadlines m c).length ≤ 1) then some []
  else if roles.length == 2 && roles.all (fun (_,r) => startsOnce r) then
    -- At most one other clock can start while a clock is running.
    -- Once both have started, only their expiry order is observable.
    some ((roles.flatMap fun (a,r) =>
      if (c.lookup a).get!.state.tag == "fresh"
      then r.program.timers.map (·.2 + 1) else []).eraseDups)
  else none

def ClockCoverage (m : Model) :=
  ∀ c dt, let ds := deadlines m c
          let plan := clockPlan m c
          ∃ t ∈ Clock.offsets plan ds,
            (∀ d ∈ ds, (d ≤ t ↔ d ≤ dt) ∧ (plan = none → dt < d → t = dt)) ∧
            (∀ a ∈ ds, ∀ b ∈ ds, (t+1-a < t+1-b ↔ dt+1-a < dt+1-b) ∧
              (t+1-a = t+1-b ↔ dt+1-a = dt+1-b)) ∧
            ∀ ps, plan = some ps → ∀ d ∈ ds, ∀ p ∈ ps,
              (d < t + p ↔ d < dt + p) ∧ (d = t + p ↔ d = dt + p)

theorem clockCoverage (m : Model) : ClockCoverage m := by
  intro c dt ds plan
  refine ⟨_,Clock.sampled plan ds dt,fun _ hd => Clock.status _ dt hd,
    fun _ ha _ hb => Clock.priority _ dt ha hb,?_⟩
  intro ps eq d hd p hp
  rw [eq]
  exact Clock.crossing dt hd hp

def allowed (m : Model) (pop : Population) : Bool :=
  m.capacities.all fun (_,limit,members) =>
    (pop.toList.map fun c => c.countP fun (a,s) => members.contains (a,s.state.tag)).sum ≤ limit

-- List.sum recurses once per case. Scan the array directly in compiled
-- code so a large population does not exhaust the host's call stack.
private def scanCapacity (m : Model) (pop : Population) : Bool :=
  m.capacities.all fun (_,limit,members) =>
    pop.foldl (fun used c => used + c.countP fun (a,s) => members.contains (a,s.state.tag)) 0 ≤ limit

@[csimp] theorem allowed_eq_scanCapacity : allowed = scanCapacity := by
  funext m p
  simp only [allowed,scanCapacity,List.sum_eq_foldl_nat,List.foldl_map,Array.foldl_toList]

structure Batch where
  population : Population
  work : List Delivery
  -- A linked cascade can leave a stage and later return to it.
  reset : List String := []
  -- Deliveries before the first reset still observe the incoming clock.
  watch : List String := []
  deriving BEq, Inhabited

-- Links, journals and undo belong to the selected case. Only the final
-- capacity check inspects the other cases.
def turnAt (m : Model) (c : Case) (e : Delivery) :=
  let trackUndo := m.edits.any (fun edit => edit.role == e.1 && edit.kind == "undo")
  (c.lookup e.1).get!.turn (m.roles.lookup e.1).get! trackUndo e.2

-- Record proposals only on request. Capacity is checked after the last
-- linked turn, so a recorded proposal alone does not establish a commit.
structure TurnLog where
  participant : String
  prior : Record
  event : Record
  answer : Result Slot Record

-- Keep the queue and the accumulated work separate. The proof of child
-- substitution follows this same loop, including refusal and exhaustion.
namespace Cascade

structure Rules where
  finish : String → List String
  journal : String → Bool
  lag : String → Slot → Nat
  links : Table Endpoint
  avoid : List (List Endpoint)

def rules (m : Model) : Rules :=
  ⟨fun a => (m.roles.lookup a).get!.finish, fun a => (m.roles.lookup a).get!.journal.isSome,
   overdue m, m.links, m.avoid⟩

structure Pending where
  current : Case
  queue : List Delivery
  work : List Delivery := []
  seen : Array (Case × List Delivery) := #[]
  reset : List String := []
  watch : List String := []
  trace : Array TurnLog := #[]

def forward (links : Table Endpoint) (a : String) (w : Record) : Option Delivery :=
  (links.lookup (a ++ "." ++ w.tag)).map fun (dest,tag) => (dest,{w with tag})

def route (links : Table Endpoint) (a : String) (ws : List Record)
    (queue work : List Delivery) : List Delivery × List Delivery :=
  ws.foldl (fun (q,out) w => match forward links a w with
    | some e => (q ++ [e],out)
    | none => (q,out ++ [(a,w)])) (queue,work)

abbrev Reply := Check (Option Batch × Array TurnLog)
abbrev Turn := Case → Delivery → Check (Result Slot Record)

def complete (avoid : List (List Endpoint)) (p : Pending) : Reply := do
  unless p.queue.isEmpty do
    throw s!"inconclusive: internal batch budget, 256 deliveries, {p.queue.length} still pending"
  if let some forbidden := avoid.find? fun group =>
      group.all (fun (a,tag) => (p.current.lookup a).get!.state.tag == tag) then
    throw s!"forbidden combination {repr forbidden}"
  return (some ⟨#[normalize p.current],p.work,p.reset,p.watch⟩,p.trace)

def run (r : Rules) (turn : Turn) (record expiry : Bool) (p : Pending)
    (first : Unit → Check (Result Slot Record)) : Nat → Reply
  | 0 => complete r.avoid p
  | fuel+1 => do
    let (a,e)::tail := p.queue | complete r.avoid p
    if p.seen.contains (p.current,p.queue) then throw "infinite internal cascade"
    let external := p.seen.isEmpty && !expiry
    let s := (p.current.lookup a).get!
    if (r.finish a).contains s.state.tag then
      if external then return (none,p.trace)
      throw s!"internal delivery {a}.{e.tag} to finished participant"
    if e.tag != "after" && r.lag a s > 0 then throw s!"delivery to overdue participant {a}"
    let watch := if !external && e.tag != "after" && !p.reset.contains a then a :: p.watch else p.watch
    let answer ← first ()
    let trace := if record then p.trace.push ⟨a,s.state,e,answer⟩ else p.trace
    match answer with
    | .reject reason =>
      if external then return (none,trace)
      throw s!"internal refusal {a}.{e.tag} {reason}"
    | .commit slot ws =>
      if !slot.stack.isEmpty && (r.finish a).contains slot.state.tag then
        throw s!"finish hides an undo in {a}.{slot.state.tag}"
      if slot.stack.length > 256 then
        throw s!"inconclusive: undo history for {a} exceeds 256 saved records"
      let reset := if slot.state.tag != s.state.tag || (r.journal a && e.tag != "undo")
        then a :: p.reset else p.reset
      let c := p.current.map fun (k,v) => (k,if k == a then slot else v)
      let (queue,work) := route r.links a ws tail p.work
      let next := {current := c,queue,work,reset,watch,trace,
                   seen := p.seen.push (p.current,p.queue) : Pending}
      run r turn record expiry next (fun _ => turn c queue.head!) fuel

end Cascade

-- Expose the first decision separately for the symbolic evaluation proof.
def cascadeWithTrace (m : Model) (sampled : Case) (input : Delivery)
    (first : Unit → Check (Result Slot Record)) (record : Bool) :
    Check (Option Batch × Array TurnLog) :=
  Cascade.run (Cascade.rules m) (turnAt m) record (input.2.tag == "after")
    {current := sampled,queue := [input]} first 256

def cascade (m : Model) (sampled : Case) (input : Delivery)
    (first : Unit → Check (Result Slot Record)) : Check (Option Batch) :=
  (cascadeWithTrace m sampled input first false).map Prod.fst

def localBatch (m : Model) (sampled : Case) (input : Delivery) :=
  cascade m sampled input (fun _ => turnAt m sampled input)

def admitted (m : Model) (pop : Population) (i : Nat) (input : Delivery) (b : Batch) :
    Check (Option Batch) := do
  if !allowed m (pop.set! i b.population[0]!) then
    if input.2.tag == "after" then throw "capacity blocks expiry"
    return none
  return some b

def deliverBatch (m : Model) (pop : Population) (i : Nat) (sampled : Case) (input : Delivery) :
    Check (Option Batch) := do
  let some b ← localBatch m sampled input | return none
  let some b ← admitted m pop i input b | return none
  return some {b with population := pop.set! i b.population[0]!}

-- The initial queue item is external unless it is an expiry. A finish
-- refuses that input independently of the payload. Linked work still goes
-- through deliverBatch, where delivery to a finish is an error.
def closedPort (m : Model) (c : Case) (ep : Endpoint) : Bool :=
  ep.2 != "after" && (m.roles.lookup ep.1).get!.finish.contains (c.lookup ep.1).get!.state.tag

def Zone.dense (m : Model) : Bool :=
  let roles := timedRoles m
  roles.length > 1 && !(roles.length == 2 && roles.all (fun (_,r) => startsOnce r))

def strip (c : Case) : Case := c.map fun (name,t) => (name,{t with age := 0})

def period (m : Model) (p : String × Slot) :=
  (m.roles.lookup p.1).get!.program.timers.lookup p.2.state.tag

def retained (m : Model) (c next : Case) (reset : List String) : List Nat :=
  (List.range next.length).filterMap fun j =>
    if j < c.length && (period m c[j]!).isSome &&
       (c[j]!.2.state.tag == next[j]!.2.state.tag && !reset.contains c[j]!.1) then
      some (j+1) else none

def stamp (m : Model) (c next : Case) (reset : List String) : Case :=
  let keep := retained m (strip c) next reset
  next.mapIdx fun j p =>
    (p.1,{p.2 with age := if keep.contains (j+1) then c[j]!.2.age else 0})

def flat (p : Population) := p.map strip

-- Only capacities inspect other cases. Keep just the selected result
-- after checking them so the same local decision can serve any index.
def decision (m : Model) (p : Population) (i : Nat) (e : Delivery) : Check (Option Batch) :=
  if closedPort m p[i]! (e.1,e.2.tag) then .ok none
  else if m.capacities.isEmpty then localBatch m p[i]! e
  else do
    let some b ← localBatch m p[i]! e | return none
    admitted m p i e b

def watched (m : Model) (c : Case) (names : List String) : List (Nat × Nat) :=
  if names.isEmpty then [] else
  (List.range c.length).filterMap fun j =>
    if names.contains c[j]!.1 then (period m c[j]!).map (j,·) else none

def onTime (m : Model) (c : Case) (names : List String) :=
  (watched m (strip c) names).all fun (j,d) => c[j]!.2.age ≤ d

def applyBatch (m : Model) (p : Population) (i : Nat) (c : Case) (b : Batch) :=
  p.set! i (stamp m c b.population[0]! b.reset)

def batch (m : Model) (pop : Population) (i : Nat) (c : Case) (e : Delivery) :
    Check (Option Batch) :=
  if closedPort m c (e.1,e.2.tag) then .ok none
  else if Zone.dense m && (e.2.tag == "after" || (firstDue m c).isNone) then
    match decision m ((flat pop).set! i (strip c)) i e with
    | .error msg => .error msg
    | .ok none => .ok none
    | .ok (some b) =>
      if onTime m c b.watch then .ok (some {b with population := applyBatch m pop i c b})
      else .error "delivery to overdue participant"
  else deliverBatch m pop i c e

def initial (m : Model) (size : Nat) : Population :=
  Array.replicate size (m.roles.map fun (a,_) => (a,{}))

namespace Host

def tick (m : Model) (dt : Nat) : String × Slot → String × Slot
  | (a,⟨⟨tag,fields⟩,age,stack,credits⟩) =>
    let r := (m.roles.lookup a).get!.program
    if (r.timers.lookup tag).isSome then (a,⟨⟨tag,fields⟩,age + dt,stack,credits⟩)
    else (a,⟨⟨tag,fields⟩,age,stack,credits⟩)

def advance (m : Model) (c : Case) (dt : Nat) : Case := c.map (tick m dt)

def atDelay (m : Model) (c : Case) (dt : Nat) :=
  let ds := deadlines m c
  advance m c (Clock.representative (clockPlan m c) ds dt)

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
    let t := Clock.representative (clockPlan m c) ds dt
    overdue m p.1 (tick m dt p).2 = shift (dt-t) (overdue m p.1 (tick m t p).2) := by
  let ds := deadlines m c
  let t := Clock.representative (clockPlan m c) ds dt
  have le : t ≤ dt := Clock.le ..
  cases timer : (m.roles.lookup p.1).get!.program.timers.lookup p.2.state.tag with
  | none => simp [overdue,tick,timer,shift]
  | some d =>
    have mem : d+1-p.2.age ∈ ds :=
      List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨p,hp,by simp [timer]⟩)
    have status : d+1-p.2.age ≤ t ↔ d+1-p.2.age ≤ dt := (Clock.status _ dt mem).1
    change overdue m p.1 (tick m dt p).2 = shift (dt-t) (overdue m p.1 (tick m t p).2)
    simp [overdue,tick,timer,shift]
    generalize p.2.age = a at status ⊢
    split <;> omega

theorem firstDue_delay (m : Model) (c : Case) (dt : Nat) :
    firstDue m (advance m c dt) = firstDue m (atDelay m c dt) := by
  let t := Clock.representative (clockPlan m c) (deadlines m c) dt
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
