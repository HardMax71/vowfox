import Fox.Equivalence.Closure
import Fox.Application.ClockWindow
import Fox.Application.Prepared

namespace Fox.Equivalence.Ordinary
open Fox.Runtime
abbrev State := Fox.Frame Record
abbrev Event := Runtime.Input Record
abbrev Model := Machine Record Record Record
abbrev Reply := List Answer × Nat

deriving instance DecidableEq for Fox.Frame

def start : State := ⟨{tag := "fresh"},[]⟩

def observe (t : Turn Record Record) : Reply × State :=
  ((t.answers,t.entered),t.frame)

def call (m : Model) (s : State) (x : Nat × Event) : Option (Reply × State) :=
  (turn m {frame := s} x.1 x.2).map observe

-- At age zero a reset cannot be distinguished from a preserved clock.
-- One positive reading per nonempty side of the expiry test suffices.
def ages : Option Nat → List Nat
  | none => [1]
  | some 0 => [0,1]
  | some (d+1) => [1,d+2]

def graph (a b : Model) (events : List Event) : Graph State (Nat × Event) where
  start := start
  valid s := decide (a.delay s.current = b.delay s.current)
  moves s := (ages (a.delay s.current)).flatMap fun k => events.map (k,·)
  next s x := agree (call a s x) (call b s x)

theorem representative (d : Option Nat) (n : Nat) :
    ∃ k ∈ ages d, n = k ∨ 0 < k ∧ d.any (n > ·) = d.any (k > ·) := by
  cases d with
  | none => exact ⟨1,by simp [ages],Or.inr ⟨by decide,rfl⟩⟩
  | some d =>
    cases d with
    | zero =>
      cases n with
      | zero => exact ⟨0,by simp [ages],Or.inl rfl⟩
      | succ n => exact ⟨1,by simp [ages],Or.inr ⟨by decide,by simp⟩⟩
    | succ d =>
      by_cases h : n > d+1
      · exact ⟨d+2,by simp [ages],Or.inr ⟨by omega,by simp [h]⟩⟩
      · exact ⟨1,by simp [ages],Or.inr ⟨by decide,by simp [h]⟩⟩

private def shift (n : Nat) (o : Reply) : Reply :=
  (o.1,if o.2 = 0 then 0 else n)

private theorem transport {m : Model} {s : State} {e : Event} {k n} {o t}
    (ok : call m s (k,e) = some (o,t)) (pos : 0 < k)
    (same : Timed.due m.delay s.current n = Timed.due m.delay s.current k) :
    call m s (n,e) = some (shift n o,t) := by
  simp only [call,Option.map_eq_some_iff] at ok
  obtain ⟨u,hu,eq⟩ := ok
  cases u
  cases eq
  unfold call
  rw [ClockWindow.turn_retime m s e pos n same,hu]
  rfl

variable {a b : Model} {events : List Event} {states : List State}

theorem allAgesFrom {root} (ok : ((graph a b events).rooted root).check states)
    {s} (hs : s ∈ states) {e} (he : e ∈ events) (n : Nat) :
    ∃ t ∈ states, ∃ o, call a s (n,e) = some (o,t) ∧ call b s (n,e) = some (o,t) := by
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 s hs
  have timer : a.delay s.current = b.delay s.current := of_decide_eq_true valid
  obtain ⟨k,hk,h⟩ := representative (a.delay s.current) n
  obtain ⟨t,ht,step⟩ := closed (k,e) (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  obtain ⟨o,ha,hb⟩ := agreed (a := call a s (k,e)) (b := call b s (k,e)) step
  refine ⟨t,ht,?_⟩
  rcases h with rfl | ⟨pos,same⟩
  · exact ⟨o,ha,hb⟩
  · exact ⟨shift n o,transport ha pos same,transport hb pos (by unfold Timed.due; rw [← timer]; exact same)⟩

theorem allAges (ok : (graph a b events).check states)
    {s} (hs : s ∈ states) {e} (he : e ∈ events) (n : Nat) :
    ∃ t ∈ states, ∃ o, call a s (n,e) = some (o,t) ∧ call b s (n,e) = some (o,t) :=
  allAgesFrom (root := start) ok hs he n

def onEvents (m : Model) (es : List Event) : Step State (Nat × {e // e ∈ es}) Reply :=
  fun s x => call m s (x.1,x.2.val)

/-- At every step the caller may supply any exact nonnegative age.
    Equality includes stage re-entry, refusal reasons, work and the stack. -/
theorem soundFrom {root} (ok : ((graph a b events).rooted root).check states) (xs : List (Nat × {e // e ∈ events})) :
    run (onEvents a events) root xs = run (onEvents b events) root xs := by
  apply continuation (states := states) _ (Graph.closed ok).1
  intro s hs x
  obtain ⟨t,ht,o,ha,hb⟩ := allAgesFrom ok hs x.2.property x.1
  simp only [onEvents,ha,hb]
  exact ⟨trivial,fun _ _ h => by cases h; exact ht⟩

theorem sound (ok : (graph a b events).check states) (xs : List (Nat × {e // e ∈ events})) :
    run (onEvents a events) start xs = run (onEvents b events) start xs :=
  soundFrom ok xs

end Fox.Equivalence.Ordinary
