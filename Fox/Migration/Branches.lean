import Fox.Migration.Adjacent
import Fox.Migration.Ports
import Fox.Migration.Guarded
import Fox.Equivalence.Invariant

/- A guarded forward change can have many images for one old stage.
   Its checked inverse has just one template per new stage. Compare
   routes in that direction, then prove that every new successor
   returns to itself through the actual guarded change. -/
namespace Fox.Migration.Branches
open Fox.History.Cycle Fox.Equivalence Coordinates

private def roundTrip (rs : Guarded.Rules) (back : Templates) (a : Effect) :=
  let old := convert back a.target
  Guarded.proves (Guarded.choices rs old) id a.target a.guard

private def edge (rs : Guarded.Rules) (back : Templates) (tags : List String) (a : Effect) :=
  decide (a.src ∉ tags) ||
    (decide (a.dst ∈ tags ∧ ((back a.src).tag == (back a.dst).tag) = (a.src == a.dst)) &&
      roundTrip rs back a)

private def stage (m n : Program) (back : Templates) (k : String) :=
  decide (m.timers.lookup (back k).tag = n.timers.lookup k) &&
    Ports.check n m back k .yes

def check (m n : Program) (rs : Guarded.Rules) (tags : List String) :=
  let back := Guarded.inverse m rs
  decide (n.runtime.canUndo = m.runtime.canUndo) &&
    tags.all (stage m n back) &&
    (commitsOf n).all (edge rs back tags)

def member (m : Program) (rs : Guarded.Rules) (tags : List String) (s : Record) :=
  let y := Guarded.forward rs s
  decide (Conversion.select rs s = [y] ∧
    Coordinates.apply (Guarded.inverse m rs) y = s ∧ y.tag ∈ tags)

def acceptsRoot (m : Program) (rs : Guarded.Rules) (tags : List String) :=
  Adjacent.accepts (member m rs tags) (Guarded.forward rs)

variable {m n : Program} {rs : Guarded.Rules} {tags : List String}
local notation "F" => Guarded.forward rs
local notation "G" => Coordinates.apply (Guarded.inverse m rs)

private theorem pair (ok : check m n rs tags) (s e : Record) (hs : member m rs tags s) :
    m.runtime.run s e = (n.runtime.run (F s) e).map (Simulation.answer G) ∧
    n.runtime.reversible (F s) e = m.runtime.reversible s e ∧
    n.runtime.delay (F s) = m.runtime.delay s := by
  obtain ⟨_,back,mem⟩ := of_decide_eq_true hs
  have stages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨time,rows⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stages _ mem)
  have clock : m.runtime.delay (G (F s)) = n.runtime.delay (F s) := of_decide_eq_true time
  obtain ⟨run,rev⟩ := Ports.decision (F s) e rows rfl
  rw [back] at run rev clock
  exact ⟨run,rev.symm,clock.symm⟩

-- A backward comparison alone could hide a wrong choice of new stage
-- when two distinct destinations recover the very same old successor.
private theorem advance (ok : check m n rs tags) {s e t ws} (hs : member m rs tags s)
    (out : n.runtime.run (F s) e = some (.commit t ws)) :
    F (G t) = t ∧ member m rs tags (G t) ∧ Adjacent.aligned F s (G t) := by
  obtain ⟨_,back,mem⟩ := of_decide_eq_true hs
  have committed : decideStep n (F s) e = .ok (.commit t ws) := by
    change (decideStep n (F s) e).toOption = _ at out
    cases h : decideStep n (F s) e <;> simp [h,Except.toOption] at out
    exact congrArg Except.ok out
  obtain ⟨a,ha,src,en,rfl⟩ := Invariant.committed committed
  have verified := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ ha
  rcases Bool.or_eq_true_iff.mp verified with absent | both
  · exact (of_decide_eq_true absent (src ▸ mem)).elim
  obtain ⟨dst,law⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨covered,reset⟩ := of_decide_eq_true dst
  let ρ := (F s).assignment "state" ++ e.assignment "event"
  obtain ⟨u,one,h⟩ := Guarded.unique law id ρ (beq_iff_eq.mpr en) (fun _ => rfl)
  change u = a.target.evaluate ρ at h
  rw [Guarded.from_source,convert_val,h] at one
  have right : F (G (a.target.evaluate ρ)) = a.target.evaluate ρ := by
    unfold Guarded.forward
    rw [one]
    rfl
  refine ⟨right,?_,?_⟩
  · unfold member
    dsimp only
    rw [right]
    exact decide_eq_true ⟨one,rfl,covered⟩
  · unfold Adjacent.aligned
    rw [right]
    apply decide_eq_true
    rw [src] at reset
    have old := congrArg Record.tag back
    change (Guarded.inverse m rs (F s).tag).tag = s.tag at old
    rw [old] at reset
    exact reset.symm

private theorem steps (ok : check m n rs tags) :
    Adjacent.Steps m n (member m rs tags) F where
  run s e hs := by
    rw [(pair ok s e hs).1]
    cases h : n.runtime.run (F s) e with
    | none => rfl
    | some a =>
      cases a with
      | reject => rfl
      | commit t ws =>
        simp only [Option.map_some,Simulation.answer,(advance ok hs h).1]
  rev s e hs := (pair ok s e hs).2.1
  next s e t ws hs out := by
    rw [(pair ok s e hs).1] at out
    obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp out
    cases a with
    | reject => contradiction
    | commit r work =>
      cases eq
      exact (advance ok hs h).2
  clock s hs := (pair ok s default hs).2.2
  undo := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem safe (ok : check m n rs tags) {s} (root : acceptsRoot m rs tags s) :
    FrameMap.Safe m.runtime n.runtime F (fun _ => True) s :=
  Adjacent.safe (steps ok) root

-- Recover the whole private frame after an arbitrary continuation.
-- The empty list also gives recovery for each supplied snapshot.
theorem recoverAfter (ok : check m n rs tags) {s} (root : acceptsRoot m rs tags s)
    {xs os t} (success : run (Ordinary.call m.runtime) s xs = some (os,t)) :
    Simulation.frame G (Simulation.frame F t) = t := by
  have every := Adjacent.members (Adjacent.reached (steps ok) root success)
  have back (r : Record) (h : r ∈ t.current :: t.stack) : G (F r) = r :=
    (of_decide_eq_true (every _ h)).2.1
  have stack : (t.stack.map F).map G = t.stack := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun r h => back r (List.mem_cons_of_mem _ h))).trans (List.map_id _)
  simp only [Simulation.frame,stack,back _ List.mem_cons_self]

end Fox.Migration.Branches
