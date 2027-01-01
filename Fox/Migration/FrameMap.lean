import Fox.Migration.RouteMap
import Fox.Migration.Review
import Fox.Application.Prepared

/- A live state rename also changes the frames in replies and undo stacks.
   Only those private names may move. Work, rejection codes, the ordering
   of answers and all timer observations remain public. -/
namespace Fox.Migration.FrameMap
open Fox.Equivalence Ordinary

abbrev Map := Record → Record
def reply (f : Map) (o : Reply) : Reply := (o.1.map (Simulation.answer f),o.2)
def project (f : Map) (p : Reply × Ordinary.State) := (reply f p.1,Simulation.frame f p.2)

-- A finite set of swaps extends a tag rename to an injection even for
-- arbitrary raw records. Each new pair fixes its source's current image.
private def swap (x y z : String) := if z = x then y else if z = y then x else z

def tags : Table String → String → String
  | [] => id
  | (x,y)::rest =>
    let f := tags rest
    swap (f x) y ∘ f

theorem injective (pairs : Table String) : Function.Injective (tags pairs) := by
  induction pairs with
  | nil => exact Function.injective_id
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    have exchange (s t : String) : Function.Injective (swap s t) := by
      intro u v same
      unfold swap at same
      split at same <;> split at same <;> grind
    exact (exchange _ _).comp ih

def Safe (a b : Ordinary.Model) (f : Map) (allowed : Ordinary.Event → Prop) (s : Ordinary.State) : Prop :=
  ∃ R : Ordinary.State → Prop, R s ∧ ∀ u, R u →
    a.delay u.current = b.delay (f u.current) ∧
    ∀ x : Nat × Ordinary.Event, allowed x.2 →
      call b (Simulation.frame f u) x = (call a u x).map (project f) ∧
      ∀ o t, call a u x = some (o,t) → R t

variable {a b : Ordinary.Model} {f : Map} {allowed : Ordinary.Event → Prop} {s : Ordinary.State}

-- A structural proof applies even to open key domains.
theorem structural (h : Simulation.Agrees a b f id) (root : Ordinary.State) :
    Safe a b f (fun _ => True) root := by
  refine ⟨fun _ => True,trivial,fun u _ => ⟨(h.delay _).symm,?_⟩⟩
  rintro ⟨age,e⟩ _
  refine ⟨?_,fun _ _ _ => trivial⟩
  have step := Simulation.command_turn h {frame := u} age e
  have mapped : Simulation.input id e = e := by cases e <;> rfl
  rw [mapped] at step
  unfold call
  change (Runtime.turn b (Simulation.store f {frame := u}) age e).map observe = _
  rw [step]
  simp only [Option.map_map]
  rfl

-- For a field rename, check the successor in the new layout at each
-- reachable source frame. No inverse projection can hide a lost value.
private def next (a b : Ordinary.Model) (f : Map) (u : Ordinary.State) (x : Nat × Ordinary.Event) : Option Ordinary.State :=
  match call a u x with
  | none => none
  | some (o,t) =>
    if call b (Simulation.frame f u) x = some (project f (o,t)) then some t else none

-- A finite prefix may enter any of several independently proved
-- regions. Each must preserve the same conversion for all later turns.
structure Frontier (a b : Ordinary.Model) (f : Map) where
  covers : Ordinary.State → Bool
  sound : ∀ t, covers t → Safe a b f (fun _ => True) t

def Frontier.empty : Frontier a b f := ⟨fun _ => false,by simp⟩

def graph (a b : Ordinary.Model) (f : Map) (es : List Ordinary.Event)
    (front : Frontier a b f := .empty) : Graph Ordinary.State (Nat × Ordinary.Event) where
  start := start
  valid u := decide (a.delay u.current = b.delay (f u.current))
  moves u := if front.covers u then [] else
    (ages (a.delay u.current)).flatMap fun k => es.map (k,·)
  next := next a b f

theorem checkedPrefix {es states} {front : Frontier a b f}
    (ok : ((graph a b f es front).rooted s).check states) :
    Safe a b f (· ∈ es) s := by
  refine ⟨fun t => t ∈ states ∨ Safe a b f (fun _ => True) t,Or.inl (Graph.closed ok).1,?_⟩
  intro u hu
  by_cases solved : Safe a b f (fun _ => True) u
  · obtain ⟨R,here,step⟩ := solved
    obtain ⟨timer,turn⟩ := step u here
    refine ⟨timer,fun x _ => ⟨(turn x trivial).1,fun o t h => Or.inr ?_⟩⟩
    exact ⟨R,(turn x trivial).2 o t h,step⟩
  have uncovered : front.covers u = false :=
    Bool.eq_false_iff.mpr fun h => solved (front.sound u h)
  obtain ⟨valid,closed⟩ := (Graph.closed ok).2 u (hu.resolve_right solved)
  simp only [Graph.rooted,graph,uncovered,Bool.false_eq_true,ite_false] at closed
  have timer : a.delay u.current = b.delay (f u.current) := of_decide_eq_true valid
  refine ⟨timer,?_⟩
  rintro ⟨n,e⟩ he
  obtain ⟨k,hk,h⟩ := representative (a.delay u.current) n
  obtain ⟨t,ht,step⟩ := closed (k,e) (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  change next a b f u (k,e) = some t at step
  unfold next at step
  split at step
  · contradiction
  next o v ha =>
    split at step
    next hb =>
      cases step
      rcases h with rfl | ⟨pos,same⟩
      · rw [ha,hb]
        exact ⟨rfl,fun _ _ h => by cases h; exact Or.inl ht⟩
      · have hb' := transport (o := reply f o) (t := Simulation.frame f t) (s := Simulation.frame f u) (m := b) hb pos
          (n := n) (by unfold Timed.due; simp only [Simulation.frame,← timer]; exact same)
        rw [transport ha pos same,hb']
        exact ⟨rfl,fun _ _ h => by cases h; exact Or.inl ht⟩
    · contradiction

theorem checked {es states} (ok : ((graph a b f es).rooted s).check states) :
    Safe a b f (· ∈ es) s := checkedPrefix ok

def restricted (m : Ordinary.Model) (allowed : Ordinary.Event → Prop) : Equivalence.Step Ordinary.State (Nat × {e // allowed e}) Reply :=
  fun u x => call m u (x.1,x.2.val)

theorem continuation (ok : Safe a b f allowed s) (xs : List (Nat × {e // allowed e})) :
    run (restricted b allowed) (Simulation.frame f s) xs =
      (run (restricted a allowed) s xs).map fun (os,t) => (os.map (reply f),Simulation.frame f t) := by
  obtain ⟨R,initial,step⟩ := ok
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨equal,stay⟩ := (step s initial).2 (x.1,x.2.val) x.2.property
    rw [run,run]
    simp only [restricted,equal]
    cases ha : call a s (x.1,x.2.val) with
    | none => rfl
    | some p =>
      obtain ⟨o,t⟩ := p
      have tail := ih (stay o t ha)
      simp only [Option.map_some,project,Option.bind_eq_bind,Option.bind_some,tail]
      cases run (restricted a allowed) t xs <;> rfl

end Fox.Migration.FrameMap
