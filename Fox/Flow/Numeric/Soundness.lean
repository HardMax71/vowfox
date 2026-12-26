import Fox.Flow.Transfer

namespace Fox.Flow.Numeric
open Host

-- Keep the input tuple symbolic. A key has finitely many possible
-- aliases, while a number ranges over the entire declared interval.
def oneOf {α} : List α → (α → Prop) → Prop
  | [], _ => False
  | [x], p => p x
  | x :: y :: xs, p => p x ∨ oneOf (y :: xs) p

theorem oneOf_iff {α} {xs : List α} {p : α → Prop} :
    oneOf xs p ↔ ∃ x ∈ xs, p x := by
  induction xs with
  | nil => simp [oneOf]
  | cons x xs ih =>
    cases xs with
    | nil => simp [oneOf]
    | cons => rw [oneOf,ih]; simp

def tuples (fixed live prior : List Int) : Table Domain → (List Int → Prop) → Prop
  | [], p => p []
  | (_,d) :: ds, p =>
    let tail := fun x => tuples fixed live (Payload.extend prior d x) ds (fun xs => p (x :: xs))
    match d with
    | .number lo hi => ∃ y : Nat, (lo ≤ y ∧ y ≤ hi) ∧ tail y
    | .key => oneOf (Payload.choices (Payload.options fixed live prior) .key) tail
    | .instant => False

theorem tuples_iff {fixed live prior ds p} :
    tuples fixed live prior ds p ↔ ∃ xs ∈ Payload.rows fixed live prior ds, p xs := by
  induction ds generalizing prior p with
  | nil => simp [tuples,Payload.rows]
  | cons hd ds ih =>
    obtain ⟨f,d⟩ := hd
    rw [tuples.eq_def,Payload.rows]
    simp only [List.mem_flatMap,List.mem_map]
    cases d with
    | instant => simp [Payload.choices]
    | key => simp [oneOf_iff,ih]; grind
    | number lo hi =>
      simp only [ih,Payload.choices,List.mem_map,List.mem_range]
      constructor
      · rintro ⟨y,hy,ys,mem,ok⟩
        exact ⟨_,⟨_,⟨y-lo,by omega,by show (↑(lo+(y-lo)) : Int) = ↑y; omega⟩,ys,mem,rfl⟩,ok⟩
      · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,ys,mem,rfl⟩,ok⟩
        exact ⟨lo+i,by omega,ys,mem,ok⟩

-- The host refuses every ordinary input to a finished participant.
-- Prove those refusals once, without expanding the payloads in each row.
def Active (m : Model) (p : Population) (a : Attempt) : Prop :=
  Permitted m p a ∧ ¬closedPort m a.sampled (a.input.1,a.input.2.tag)

def ports (m : Model) (c : Case) := m.accepts.filter fun ep => !closedPort m c ep

def choices (m : Model) (c : Case) (a : Attempt) :=
  oneOf (Clock.offsets (clockPlan m c) (deadlines m c)) fun d =>
    let t := advance m c d
    match firstDue m t with
    | some name => a = ⟨0,t,(name,⟨"after",[]⟩)⟩
    | none => oneOf (ports m c) fun ep =>
      tuples (fixedKeys m) (liveKeys c) [] (schema m ep) fun row =>
        a = ⟨0,t,message m ep row⟩

theorem choices_iff {m c a} (clear : lock m #[c] = none) (only : offered m c = []) :
    choices m c a ↔ Active m #[c] a := by
  have incoming (e : Delivery) :
      (oneOf (ports m c) fun ep => tuples (fixedKeys m) (liveKeys c) [] (schema m ep)
        fun row => e = message m ep row) ↔
      Incoming m c e ∧ ¬closedPort m c (e.1,e.2.tag) := by
    simp only [oneOf_iff,tuples_iff,Payload.represented,Incoming,only,List.not_mem_nil,false_or,
      ports,List.mem_filter,Bool.not_eq_true,Bool.not_eq_true']
    constructor
    · rintro ⟨ep,⟨mem,h⟩,_,⟨raw,hv,rfl⟩,rfl⟩
      exact ⟨⟨ep,mem,raw,hv,rfl⟩,h⟩
    · rintro ⟨⟨ep,mem,raw,hv,rfl⟩,h⟩
      exact ⟨ep,⟨mem,h⟩,_,⟨raw,hv,rfl⟩,rfl⟩
  unfold choices
  rw [oneOf_iff]
  constructor
  · rintro ⟨d,hd,h⟩
    dsimp only at h
    have eq : atDelay m c d = advance m c d := by simp [atDelay,Clock.fixed hd]
    split at h
    · rename_i name due
      subst a
      simp only [Active,Permitted,clear,show #[c][0]! = c by rfl]
      exact ⟨⟨Nat.zero_lt_succ _,d,eq,by rw [due]⟩,by simp [closedPort]⟩
    · rename_i due
      simp only [oneOf_iff,tuples_iff,Payload.represented] at h
      obtain ⟨ep,mem,_,⟨raw,hv,rfl⟩,rfl⟩ := h
      obtain ⟨mem,opened⟩ := List.mem_filter.mp mem
      simp only [Active,Permitted,clear,show #[c][0]! = c by rfl]
      refine ⟨⟨Nat.zero_lt_succ _,d,eq,?_⟩,?_⟩
      · rw [due]
        exact .inr ⟨ep,mem,raw,hv,rfl⟩
      · rw [← eq,closedPort_delay]
        simpa [message] using opened
  · obtain ⟨i,t,e⟩ := a
    simp only [Active,Permitted,clear]
    rintro ⟨⟨hi,d,ht,he⟩,opened⟩
    have : i = 0 := by simpa using hi
    subst i
    change atDelay m c d = t at ht
    subst t
    let r := Clock.representative (clockPlan m c) (deadlines m c) d
    refine ⟨r,Clock.sampled ..,?_⟩
    change (match firstDue m (advance m c d) with
      | some name => e = (name,⟨"after",[]⟩)
      | none => Incoming m c e) at he
    rw [firstDue_delay] at he
    split at he
    · rename_i due
      change firstDue m (advance m c r) = _ at due
      rw [due,he]
      rfl
    · rename_i due
      change firstDue m (advance m c r) = _ at due
      rw [due]
      simp only [Host.Attempt.mk.injEq,show atDelay m c d = advance m c r by rfl,true_and]
      rw [closedPort_delay] at opened
      exact (incoming _).mpr ⟨he,opened⟩

-- With several timers, the first expiry can leave another overdue.
-- No delay or external input is permitted until all of them have run.
theorem forced_iff {m c a name} (locked : lock m #[c] = some 0)
    (first : firstDue m c = some name) :
    Active m #[c] a ↔ a = ⟨0,c,(name,⟨"after",[]⟩)⟩ := by
  have eq : Permitted m #[c] a ↔ a = ⟨0,c,(name,⟨"after",[]⟩)⟩ := by
    obtain ⟨i,t,e⟩ := a
    simp [Permitted,locked,Attempt.mk.injEq]
    intro hi
    subst i
    simp [first]
  rw [Active,eq,and_iff_left_of_imp]
  rintro rfl
  simp [closedPort]

def run (m : Model) (p : Population) (a : Attempt) :=
  (batch m p a.index a.sampled a.input).map (Option.map Batch.population)

def Covered (R : Nat → Population → Prop) (js : List Nat) (r : Check (Option Population)) :=
  r = .ok none ∨ ∃ j ∈ js, ∃ q, R j q ∧ r = .ok (some q)

structure Row (m : Model) (R : Nat → Population → Prop) (p : Population) (js : List Nat) : Prop where
  cover : ∀ a, Permitted m p a → Covered R js (run m p a)
  realize : ∀ j ∈ js, ∃ a, Permitted m p a ∧ ∃ q, R j q ∧ run m p a = .ok (some q)

variable {m : Model} {p q : Population} {js : List Nat} {R : Nat → Population → Prop}

theorem Row.ofActive
    (cover : ∀ a, Active m p a → Covered R js (run m p a))
    (realize : ∀ j ∈ js, ∃ a, Active m p a ∧ ∃ q, R j q ∧ run m p a = .ok (some q)) :
    Row m R p js := by
  constructor
  · intro a ha
    by_cases h : closedPort m a.sampled (a.input.1,a.input.2.tag)
    · exact .inl (by simp [run,batch,h,Except.map])
    exact cover a ⟨ha,h⟩
  · intro j hj
    obtain ⟨a,ha,rest⟩ := realize j hj
    exact ⟨a,ha.1,rest⟩

theorem run_step : Step m p q ↔ ∃ a, Permitted m p a ∧ run m p a = .ok (some q) := by
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  unfold run
  cases batch m p a.index a.sampled a.input with
  | error => simp [Except.map]
  | ok r => cases r <;> simp [Except.map]

theorem Row.total (h : Row m R p js) : Total m p := by
  intro a ha
  have v := h.cover a ha
  unfold Covered run at v
  cases b : batch m p a.index a.sampled a.input with
  | error => simp [b,Except.map] at v
  | ok => exact ⟨_,rfl⟩

theorem Row.project (h : Row m R p js) (step : Step m p q) : ∃ j ∈ js, R j q := by
  obtain ⟨a,ha,eq⟩ := run_step.mp step
  have v := h.cover a ha
  simp [eq,Covered] at v
  exact v

structure Certificate (m : Model) (ns : List Population) (g : CTL.Graph)
    (R : Nat → Population → Prop) : Prop where
  initial : R 0 (Flow.initial m 1)
  view : ∀ {i p}, R i p → i < g.length ∧
    ∀ b a, reads m (ns[i]?.getD #[]) b a = reads m p b a
  rows : ∀ {i p}, R i p → Row m R p (Graph.row g i)

variable {ns : List Population} {g : CTL.Graph}

theorem Certificate.bisim (h : Certificate m ns g R) : Bisimulation m ns g R where
  view := h.view
  project hp step := (h.rows hp).project step
  lift hp mem := by
    obtain ⟨a,ha,y,hy,eq⟩ := (h.rows hp).realize _ mem
    exact ⟨y,run_step.mpr ⟨a,ha,eq⟩,hy⟩

theorem Certificate.total (h : Certificate m ns g R) (p) (hp : Host.Reachable m 1 p) : Total m p := by
  suffices ∃ i, R i p by
    obtain ⟨i,hi⟩ := this
    exact (h.rows hi).total
  induction hp with
  | initial => exact ⟨0,h.initial⟩
  | next _ step ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,_,hj⟩ := (h.rows hi).project step
    exact ⟨j,hj⟩

-- The flow language observes participant tags and deadlock. Amounts,
-- keys and clocks affect the step relation, checked separately by Row.
def tags (c : Case) := c.map fun (name,s) => (name,s.state.tag)

private theorem finished_tags (m : Model) (c : Case) :
    m.finished c = (tags c).all (fun (a,t) => (m.roles.lookup a).get!.finish.contains t) := by
  simp [Model.finished,tags,Function.comp_def]

private theorem lookup_tags (c : Case) (a : String) :
    (c.lookup a).get!.state.tag = ((tags c).lookup a).getD (default : Slot).state.tag := by
  induction c with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨name,s⟩ := p
    simp only [tags,List.map_cons,List.lookup_cons] at ih ⊢
    split <;> first | rfl | exact ih

theorem sameView (m : Model) (c d : Case) (eq : tags c = tags d) (b : Bool) (a : Observation) :
    reads m #[c] b a = reads m #[d] b a := by
  have done : m.finished c = m.finished d := by rw [finished_tags,finished_tags m d,eq]
  cases a with
  | deadlock => simp [reads,done]
  | finished idx =>
    cases idx with
    | none => simp [reads,done]
    | some k =>
      change m.finished #[c][k-1]! = m.finished #[d][k-1]!
      cases k <;> try exact done
      rename_i k
      cases k <;> first | exact done | rfl
  | state k role tag =>
    have same : (c.lookup role).get!.state.tag = (d.lookup role).get!.state.tag := by
      rw [lookup_tags,lookup_tags d,eq]
    cases k with
    | zero => simp [reads,same]
    | succ k => cases k <;> simp [reads,same]

-- Take the decision out of the cascade before reducing the remaining
-- closed control structure. The work list still passes through batch.
def finish (m : Model) (p : Population) (a : Attempt) (result : Result Slot Record) :=
  let step : Check (Option Batch) := do
    let some b ← cascade m a.sampled a.input (fun _ => .ok result) | return none
    let some b ← admitted m p a.index a.input b | return none
    return some {b with population := p.set! a.index b.population[0]!}
  step.map (Option.map Batch.population)

theorem run_open {a : Attempt} {result : Result Slot Record}
    (port : closedPort m a.sampled (a.input.1,a.input.2.tag) = false)
    (simple : Zone.dense m = false)
    (turn : turnAt m a.sampled a.input = .ok result) :
    run m p a = finish m p a result := by
  simp only [run,batch,port,simple,Bool.false_and,Bool.false_eq_true,if_false,deliverBatch,
    localBatch,turn,finish]
  rfl

def slotResult (s : Slot) : Answer → Result Slot Record
  | .reject c => .reject c
  | .commit t ws => .commit {s with state := t,stack := [],age := if t.tag == s.state.tag then s.age else 0} ws

theorem plain {r : Role} {s : Slot} {e : Record} {d : Answer}
    (normal : (e.tag == "undo") = false) (plain : r.journal = none)
    (step : decideStep r.program s.state e = .ok d) :
    s.turn r false e = .ok (slotResult s d) := by
  rw [Slot.turn]
  simp only [normal,plain,Bool.false_eq_true,if_false,Bind.bind,Except.bind,step]
  cases d <;> rfl

theorem selected {p : Program} {s e : Record} {r : Route} {b : Rule}
    (route : p.route s.tag e.tag = .ok r)
    (domain : r.domain.holds (s.assignment "state" ++ e.assignment "event") = true)
    (rule : r.rules.filter (·.enabled.holds (s.assignment "state" ++ e.assignment "event")) = [b]) :
    decideStep p s e = .ok (evaluateAnswer (s.assignment "state" ++ e.assignment "event") b.result) := by
  simp only [decideStep,route,Bind.bind,Except.bind,Pure.pure,Except.pure,domain,rule,if_true]

-- Elaborator reduction stops at library implementation details such as
-- array iteration. Submit reflexivity directly for kernel checking.
open Lean Elab Tactic in
elab "numeric_rfl" : tactic => do
  let g ← getMainGoal
  let some (_,_,rhs) := (← g.getType).consumeMData.eq? | throwError "expected equality"
  g.assign (← Meta.mkEqRefl rhs)
  replaceMainGoal []
end Fox.Flow.Numeric
