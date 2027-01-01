import Fox.Application.Schedules
import Fox.Migration.Distinguish

namespace Fox.Migration.Timing
open Fox.Equivalence Fox.Placement Fox.Flow.Zone ClockWindow

-- Coordinate zero is the snapshot. There is no preceding delivery in
-- the reviewed history to constrain how long we wait for the first one.
def between (r : Range) (i : Nat) : Matrix :=
  [⟨i,i+1,-(r.low : Int)⟩,⟨i+1,i,r.high⟩]

theorem between_iff (r : Range) (i : Nat) (v : Valuation) :
    Sat (between r i) v ↔ r.low ≤ v (i+1) - v i ∧ v (i+1) - v i ≤ r.high := by
  simp [between,Sat,Bound.holds]
  omega

def deadline (o : Origin) (i d hint : Nat) :=
  if hint ≤ d then o.le i d else (o.le i d).flip

theorem deadline_iff (o : Origin) (i d hint : Nat) (v : Valuation) :
    (deadline o i d hint).holds v ↔ (o.age i v ≤ d ↔ hint ≤ d) := by
  by_cases h : hint ≤ d <;> simp [deadline,h,flip_iff,Origin.le_iff]

-- Keep the side of expiry and any required positive reading. At zero,
-- evaluate a positive representative if one is available on that side.
-- This distinguishes a clock reset from a same-stage commit. When the
-- only permitted age is zero, keeping the old origin has the same effect.
private def probe (timer : Option Nat) (hint : Nat) :=
  if hint = 0 ∧ timer ≠ some 0 then 1 else hint

private def window (r : Range) (k : Nat) (o : Origin) (timer : Option Nat) (hint : Nat) :=
  (if k = 0 then [⟨0,1,0⟩] else between r k) ++
  (timer.toList.map fun d => deadline o (k+1) d hint) ++
  (if hint > 0 then [(o.le (k+1) 0).flip] else [])

private def build (r : Range) (m : Ordinary.Model) (s : Ordinary.State)
    (k : Nat) (o : Origin) : Distinguish.Word → Option Matrix
  | [] => some []
  | (hint,e)::path => do
    let timer := m.delay s.current
    let (answer,t) ← Ordinary.call m s (probe timer hint,e)
    let rest ← build r m t (k+1) (o.next (k+1) (answer.2 == 0)) path
    return window r k o timer hint ++ rest

def constraints (r : Range) (m : Ordinary.Model) (root : Ordinary.State)
    (age : Nat) (path : Distinguish.Word) :=
  build r m root 0 ⟨0,age⟩ path

inductive Failure where
  | noSchedule
  | unknown
  | replay

def propose (r : Range) (m : Ordinary.Model) (s : Ordinary.State)
    (age : Nat) (path : Distinguish.Word) : Except Failure (List Nat) := do
  let some z := constraints r m s age path | throw .replay
  match Placement.solve path.length z with
  | .point atMs _ _ => return (List.range path.length).map fun i => atMs (i+1) - atMs i
  | .empty _ => throw .noSchedule
  | .unknown => throw .unknown

-- An independent description in elapsed milliseconds. At each call the
-- previous reply supplies the saved age. There are no clock origins or
-- difference bounds in this definition. A positive representative must
-- remain positive so a reset stays observable.
def Fits (r : Range) (m : Ordinary.Model) (t : Nat → Nat)
    (s : Ordinary.State) (age k : Nat) : Distinguish.Word → Prop
  | [] => True
  | (hint,e)::path =>
    let dt := t (k+1) - t k
    let now := age + dt
    t k ≤ t (k+1) ∧ (k = 0 ∨ r.low ≤ dt ∧ dt ≤ r.high) ∧
    (0 < hint → 0 < now) ∧ Timed.due m.delay s.current now = Timed.due m.delay s.current hint ∧
    ∃ answer u, Ordinary.call m s (now,e) = some (answer,u) ∧
      Fits r m t u (now-answer.2) (k+1) path

private def coords (t : Nat → Nat) : Valuation := fun i => t i

private theorem window_iff (r : Range) (m : Ordinary.Model) (s : Ordinary.State)
    (k : Nat) (o : Origin) (hint : Nat) (t : Nat → Nat) :
    Sat (window r k o (m.delay s.current) hint) (coords t) ↔
      t k ≤ t (k+1) ∧ (k = 0 ∨ r.low ≤ t (k+1) - t k ∧ t (k+1) - t k ≤ r.high) ∧
      (0 < hint → 0 < o.age (k+1) (coords t)) ∧
      Timed.due m.delay s.current (o.age (k+1) (coords t)) = Timed.due m.delay s.current hint := by
  have wait : Sat (if k = 0 then [⟨0,1,0⟩] else between r k) (coords t) ↔
      t k ≤ t (k+1) ∧ (k = 0 ∨ r.low ≤ t (k+1) - t k ∧ t (k+1) - t k ≤ r.high) := by
    by_cases zero : k = 0
    · simp [zero,Sat,Bound.holds,coords]; omega
    · simp only [zero,ite_false,between_iff,coords,false_or]
      omega
  have side : Sat ((m.delay s.current).toList.map fun d => deadline o (k+1) d hint)
        (coords t) ↔
      Timed.due m.delay s.current (o.age (k+1) (coords t)) =
        Timed.due m.delay s.current hint := by
    unfold Timed.due
    cases m.delay s.current <;> simp [Sat,deadline_iff]
    omega
  have positive : Sat (if hint > 0 then [(o.le (k+1) 0).flip] else []) (coords t) ↔
      (0 < hint → 0 < o.age (k+1) (coords t)) := by
    split <;> simp [Sat,flip_iff,Origin.le_iff] <;> omega
  rw [window,sat_append,sat_append,wait,side,positive]
  simp only [and_assoc,and_comm]

private theorem probe_cases {m : Ordinary.Model} {s : Ordinary.State} {hint now : Nat}
    (side : Timed.due m.delay s.current now = Timed.due m.delay s.current hint) :
    let k := probe (m.delay s.current) hint
    (0 < k ∧ Timed.due m.delay s.current now = Timed.due m.delay s.current k) ∨
      (now = 0 ∧ k = 0) := by
  by_cases pos : 0 < probe (m.delay s.current) hint
  · have eq : Timed.due m.delay s.current hint =
        Timed.due m.delay s.current (probe (m.delay s.current) hint) := by
      unfold probe
      split
      · rename_i h
        simp only [Timed.due,h.1]
        cases timer : m.delay s.current with
        | none => rfl
        | some d =>
          have := h.2
          simp [timer] at this
          simp
          omega
      · rfl
    exact .inl ⟨pos,side.trans eq⟩
  · have only : hint = 0 ∧ m.delay s.current = some 0 := by
      unfold probe at pos
      split at pos <;> simp_all
    exact .inr ⟨by simpa [Timed.due,only.1,only.2] using side, by omega⟩

private theorem probe_call {m : Ordinary.Model} {s : Ordinary.State} {e hint answer u now}
    (call : Ordinary.call m s (probe (m.delay s.current) hint,e) = some (answer,u))
    (side : Timed.due m.delay s.current now = Timed.due m.delay s.current hint) :
    ∃ actual, Ordinary.call m s (now,e) = some (actual,u) ∧
      now-actual.2 = if answer.2 = 0 then now else 0 := by
  rcases probe_cases (s := s) side with ⟨pos,same⟩ | ⟨zero,eq⟩
  · refine ⟨_,Ordinary.transport call pos same,?_⟩
    simp [Ordinary.shift]
    split <;> simp_all
  · rw [zero]
    exact ⟨answer,by rwa [eq] at call,by simp⟩

-- The builder is partial, but any actual execution in the specified
-- clock regions supplies a successful probe at every step.
private theorem build_exists {r m s k age path t}
    (fits : Fits r m t s age k path) (o : Origin) :
    ∃ z, build r m s k o path = some z := by
  induction path generalizing s age k o with
  | nil => exact ⟨[],rfl⟩
  | cons x path ih =>
    obtain ⟨hint,e⟩ := x
    rw [Fits] at fits
    obtain ⟨_,_,_,side,answer,u,hit,tail⟩ := fits
    let now := age + (t (k+1) - t k)
    have frame : (Ordinary.call m s (probe (m.delay s.current) hint,e)).map Prod.snd =
        (Ordinary.call m s (now,e)).map Prod.snd := by
      rcases probe_cases (s := s) side with ⟨pos,same⟩ | ⟨zero,eq⟩
      · unfold Ordinary.call
        rw [ClockWindow.turn_retime m s e pos now same]
        simp only [Option.map_map]
        rfl
      · rw [show now = 0 from zero,eq]
    rw [show Ordinary.call m s (now,e) = _ from hit,Option.map_some] at frame
    obtain ⟨⟨response,v⟩,call,rfl⟩ := Option.map_eq_some_iff.mp frame
    obtain ⟨rest,h⟩ := ih tail (o.next (k+1) (response.2 == 0))
    simp [build,call,h]

private theorem build_iff {r m s k o path z}
    (made : build r m s k o path = some z) (t : Nat → Nat)
    (prior : t o.index ≤ t k) :
    Sat z (coords t) ↔ Fits r m t s (o.age k (coords t)) k path := by
  induction path generalizing s k o z with
  | nil =>
    simp [build] at made
    simp [made,Fits,Sat]
  | cons x path ih =>
    obtain ⟨hint,e⟩ := x
    simp only [build,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨⟨answer,u⟩,call,rest,built,rfl⟩ := made
    rw [sat_append,window_iff,Fits]
    dsimp only
    by_cases later : t k ≤ t (k+1)
    · have advance : o.age (k+1) (coords t) =
          o.age k (coords t) + (t (k+1) - t k) := by
        simp only [Origin.age,coords]
        omega
      rw [← advance]
      by_cases side : Timed.due m.delay s.current (o.age (k+1) (coords t)) =
          Timed.due m.delay s.current hint
      · obtain ⟨actual,hit,elapsed⟩ := probe_call call side
        have earlier : t (o.next (k+1) (answer.2 == 0)).index ≤ t (k+1) := by
          unfold Origin.next
          split
          · exact Nat.le_trans prior later
          · exact Nat.le_refl _
        have age : (o.next (k+1) (answer.2 == 0)).age (k+1) (coords t) =
            o.age (k+1) (coords t) - actual.2 := by
          rw [elapsed]
          by_cases reset : answer.2 = 0 <;> simp [Origin.next,reset,Origin.age]
        rw [ih built earlier,age]
        simp [hit,side,and_assoc]
      · simp [side]
    · simp [later]

theorem constraints_iff {r m s age path z}
    (made : constraints r m s age path = some z) (t : Nat → Nat) :
    Sat z (fun i => (t i : Int)) ↔ Fits r m t s age 0 path := by
  change Sat z (coords t) ↔ _
  simpa [Origin.age] using build_iff made t (Nat.le_refl _)

theorem compile_iff (r m s age path) (t : Nat → Nat) :
    (∃ z, constraints r m s age path = some z ∧ Sat z (fun i => (t i : Int))) ↔
      Fits r m t s age 0 path := by
  constructor
  · rintro ⟨_,made,sat⟩
    exact (constraints_iff made t).mp sat
  · intro fit
    obtain ⟨z,made⟩ := build_exists fit ⟨0,age⟩
    exact ⟨z,made,(constraints_iff made t).mpr fit⟩

theorem propose_sound {r m s age path waits}
    (ok : propose r m s age path = .ok waits) :
    ∃ t, t 0 = 0 ∧ Fits r m t s age 0 path ∧
      waits = (List.range path.length).map fun i => t (i+1) - t i := by
  cases made : constraints r m s age path with
  | none => simp [propose,made] at ok
  | some z =>
    cases h : Placement.solve path.length z with
    | unknown | empty => simp [propose,made,h] at ok
    | point t zero sat =>
      refine ⟨t,zero,(constraints_iff made t).mp sat,?_⟩
      simpa [propose,made,h,Pure.pure,Except.pure] using ok.symm

-- An impossibility concerns this particular word and its clock regions.
-- It gives no verdict on other proposals or on the migration itself.
theorem noSchedule {r m s age path}
    (no : propose r m s age path = .error .noSchedule) (t : Nat → Nat) :
    ¬ Fits r m t s age 0 path := by
  cases made : constraints r m s age path with
  | none => simp [propose,made] at no; cases no
  | some z =>
    cases h : Placement.solve path.length z with
    | unknown | point => simp [propose,made,h] at no; cases no
    | empty bad => exact fun fit => bad _ ((constraints_iff made t).mpr fit)

end Fox.Migration.Timing
