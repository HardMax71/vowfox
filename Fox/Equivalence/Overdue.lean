import Fox.Equivalence.Ordinary
import Fox.Equivalence.Explore

/- Changing a period may be harmless on a particular job after both
   expiry instants. Check every possible first turn, including expiry
   followed by a message or undo. From each successor require the usual
   closure for all ages. A return to the original stage is a new visit
   and must satisfy that stronger check too. -/
namespace Fox.Equivalence.Overdue
open Ordinary

abbrev Saved := State × Nat

def wakeIn (m : Ordinary.Model) (s : Saved) :=
  (m.delay s.1.current).map (fun d => d + 1 - s.2)

-- The host advances the saved age by a nonnegative amount. Stage changes
-- during the turn move the clock origin, including changes caused by undo.
def step (m : Ordinary.Model) (es : List Event) :
    Step Saved (Nat × {e // e ∈ es}) (Reply × Saved × Option Nat) :=
  fun s x =>
    let age := s.2 + x.1
    (call m s.1 (age,x.2.val)).map fun (o,t) =>
      let next := (t,age-o.2)
      ((o,next,wakeIn m next),next)

private def due (m : Ordinary.Model) (root : Saved) :=
  Timed.due m.delay root.1.current root.2

private def first (a b : Ordinary.Model) (root : Saved) (e : Event) :=
  agree (call a root.1 (root.2,e)) (call b root.1 (root.2,e))

private def initial (a b : Ordinary.Model) (es : List Event) (root : Saved) (states : List State) :=
  due a root && due b root &&
    es.all fun e => (first a b root e).any fun t => decide (t ∈ states)

def Covered (a b : Ordinary.Model) (es : List Event) (root : Saved) : Prop :=
  ∃ k states, ((graph a b es).rooted k).check states = true ∧
    (root.1 ∈ states ∨ initial a b es root states = true)

variable {a b : Ordinary.Model} {es : List Event} {root : Saved}

theorem ofClosed (h : ∃ states, ((graph a b es).rooted root.1).check states = true) :
    Covered a b es root := by
  obtain ⟨states,ok⟩ := h
  exact ⟨root.1,states,ok,.inl (Graph.closed ok).1⟩

-- Use the shared search budget and independently check first-turn
-- coverage. The set search may propose any states.
def prove (a b : Ordinary.Model) (es : List Event) (root : Saved) :
    Option (Nat × Nat × PLift (Covered a b es root)) := do
  guard (due a root && due b root && es.length ≤ edgeLimit)
  let k :: others ← es.mapM (first a b root) | none
  let (steps,⟨states,ok⟩) ← exploreTogether ((graph a b es).rooted k) others
  guard (states.length + 1 ≤ stateLimit && steps + es.length ≤ edgeLimit)
  if init : initial a b es root states then
    return (states.length + 1,steps + es.length,⟨k,states,ok,.inr init⟩)
  none

private theorem past {m : Ordinary.Model} (late : due m root) (dt : Nat) :
    0 < root.2 ∧ Timed.due m.delay root.1.current (root.2 + dt) =
      Timed.due m.delay root.1.current root.2 ∧ wakeIn m root = some 0 := by
  unfold due Timed.due at late
  obtain ⟨d,h,t⟩ := (Option.any_eq_true ..).mp late
  have lt : d < root.2 := of_decide_eq_true t
  have later := Nat.lt_of_lt_of_le lt (Nat.le_add_right root.2 dt)
  simp [Timed.due,wakeIn,h,lt,later,Nat.sub_eq_zero_of_le lt]
  omega

private theorem firstTurn {states} (init : initial a b es root states)
    {e} (he : e ∈ es) (dt : Nat) :
    ∃ t ∈ states, ∃ o, call a root.1 (root.2 + dt,e) = some (o,t) ∧
      call b root.1 (root.2 + dt,e) = some (o,t) := by
  simp only [initial,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true,decide_eq_true_eq] at init
  obtain ⟨t,h,mem⟩ := init.2 e he
  obtain ⟨o,ha,hb⟩ := agreed (a := call a root.1 (root.2,e)) (b := call b root.1 (root.2,e)) h
  obtain ⟨pos,ea,_⟩ := past init.1.1 dt
  have eb := (past init.1.2 dt).2.1
  exact ⟨t,mem,_,transport ha pos ea,transport hb pos eb⟩

theorem remaining (ok : Covered a b es root) : wakeIn a root = wakeIn b root := by
  obtain ⟨_,_,closed,mem | init⟩ := ok
  · have eq : a.delay root.1.current = b.delay root.1.current :=
      of_decide_eq_true ((Graph.closed closed).2 _ mem).1
    simp [wakeIn,eq]
  · obtain ⟨⟨ha,hb⟩,_⟩ := (Bool.and_eq_true_iff.mp init).imp_left Bool.and_eq_true_iff.mp
    exact (past ha 0).2.2.trans (past hb 0).2.2.symm

/-- At every finite prefix both machines give the same ordered answers,
    committed frame, saved age and remaining wake delay. This assumes a
    faithful initial age and a nonnegative elapsed time before each call. -/
theorem soundFrom (ok : Covered a b es root) (xs : List (Nat × {e // e ∈ es})) :
    run (step a es) root xs = run (step b es) root xs := by
  obtain ⟨_,states,closed,init⟩ := ok
  apply continuationOn (P := fun s : Saved => s = root ∨ s.1 ∈ states) _ (.inl rfl) xs
  intro s hs x
  have both : ∃ t ∈ states, ∃ o, call a s.1 (s.2+x.1,x.2.val) = some (o,t) ∧
      call b s.1 (s.2+x.1,x.2.val) = some (o,t) := by
    rcases hs with rfl | mem
    · rcases init with mem | late
      · exact allAgesFrom closed mem x.2.property _
      · exact firstTurn late x.2.property _
    · exact allAgesFrom closed mem x.2.property _
  obtain ⟨t,mem,o,ha,hb⟩ := both
  have eq : a.delay t.current = b.delay t.current :=
    of_decide_eq_true ((Graph.closed closed).2 _ mem).1
  simp only [step,ha,hb,Option.map_some,wakeIn,eq]
  exact ⟨trivial,fun _ _ h => by cases h; exact .inr mem⟩

end Fox.Equivalence.Overdue
