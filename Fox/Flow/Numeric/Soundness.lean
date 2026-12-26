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

def choices (m : Model) (c : Case) (a : Attempt) :=
  oneOf (Clock.offsets (clockPlan m c) (deadlines m c)) fun d =>
    let t := advance m c d
    match firstDue m t with
    | some name => a = ⟨0,t,(name,⟨"after",[]⟩)⟩
    | none => oneOf m.accepts fun ep =>
      tuples (fixedKeys m) (liveKeys c) [] (schema m ep) fun row =>
        a = ⟨0,t,message m ep row⟩

theorem choices_iff {m c a} (clear : lock m #[c] = none) (only : offered m c = []) :
    choices m c a ↔ Permitted m #[c] a := by
  have incoming (e : Delivery) :
      (oneOf m.accepts fun ep => tuples (fixedKeys m) (liveKeys c) [] (schema m ep)
        fun row => e = message m ep row) ↔ Incoming m c e := by
    simp only [oneOf_iff,tuples_iff,Payload.represented,Incoming,only,List.not_mem_nil,false_or]
    grind
  unfold choices
  rw [oneOf_iff]
  constructor
  · rintro ⟨d,hd,h⟩
    dsimp only at h
    have eq : atDelay m c d = advance m c d := by simp [atDelay,Clock.fixed hd]
    split at h
    · rename_i name due
      subst a
      simp only [Permitted,clear,show #[c][0]! = c by rfl]
      exact ⟨Nat.zero_lt_succ _,d,eq,by rw [due]⟩
    · rename_i due
      simp only [oneOf_iff,tuples_iff,Payload.represented] at h
      obtain ⟨ep,mem,_,⟨raw,hv,rfl⟩,rfl⟩ := h
      simp only [Permitted,clear,show #[c][0]! = c by rfl]
      refine ⟨Nat.zero_lt_succ _,d,eq,?_⟩
      rw [due]
      exact .inr ⟨ep,mem,raw,hv,rfl⟩
  · obtain ⟨i,t,e⟩ := a
    simp only [Permitted,clear]
    rintro ⟨hi,d,ht,he⟩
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
      exact (incoming _).mpr he

def run (m : Model) (p : Population) (a : Attempt) :=
  (batch m p a.index a.sampled a.input).map (Option.map Batch.population)

def Covered (R : Nat → Population → Prop) (js : List Nat) (r : Check (Option Population)) :=
  r = .ok none ∨ ∃ j ∈ js, ∃ q, R j q ∧ r = .ok (some q)

structure Row (m : Model) (R : Nat → Population → Prop) (p : Population) (js : List Nat) : Prop where
  cover : ∀ a, Permitted m p a → Covered R js (run m p a)
  realize : ∀ j ∈ js, ∃ a, Permitted m p a ∧ ∃ q, R j q ∧ run m p a = .ok (some q)

variable {m : Model} {p q : Population} {js : List Nat} {R : Nat → Population → Prop}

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

theorem sameView (m : Model) (name tag : String) (fs gs : Values) (b : Bool) (a : Observation) :
    reads m #[[(name,{state := ⟨tag,fs⟩})]] b a =
    reads m #[[(name,{state := ⟨tag,gs⟩})]] b a := by
  cases a with
  | deadlock => simp [reads,Model.finished]
  | finished idx =>
    cases idx with
    | none => simp [reads,Model.finished]
    | some k =>
      cases k <;> first | rfl | skip
      rename_i k
      cases k <;> rfl
  | state k role tag =>
    cases k <;> try rename_i k
    all_goals try cases k
    all_goals simp [reads,List.lookup] <;> split <;> rfl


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
