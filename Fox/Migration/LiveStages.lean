import Fox.Migration.Representation
import Fox.Equivalence.Invariant

/- A change may affect new cases only. Propose a set of live stages from
   every supplied current and undo record. Recheck closure independently
   on both sides, including expiry commits, before using that restriction. -/
namespace Fox.Migration.LiveStages
open Fox.Equivalence Fox.Equivalence.Invariant Fox.History.Cycle

abbrev Stages := List String

def discover (m : Program) (roots : List Ordinary.State) : Stages := Id.run do
  let mut names := (roots.flatMap fun s => (s.current :: s.stack).map (·.tag)).eraseDups
  let steps := commitsOf m
  for _ in [:m.states.length + 1] do
    let size := names.length
    for a in steps do
      if names.contains a.src && !names.contains a.dst then names := a.dst :: names
    if names.length == size then break
  return names

def only (names : Stages) (tag : String) : List Expr :=
  if names.contains tag then [] else [.no]

def target (rows : Representation.Rows) (names : Stages) :=
  names.map fun k => (Representation.forward rows k).tag

def within (names : Stages) (s : Ordinary.State) :=
  accepts (only names) s.current && s.stack.all (accepts (only names))

def acceptsRoot (rows : Representation.Rows) (names : Stages) (s : Ordinary.State) :=
  within names s && within (target rows names)
    (Simulation.frame (Coordinates.apply (Representation.forward rows)) s)

def verify (m n : Program) (rows : Representation.Rows) (names : Stages) :=
  let I := only names
  let J := only (target rows names)
  Invariant.check I m && Invariant.check J n &&
    Representation.check (guardI I m) (guardI J n) rows

private theorem good {names s} (ok : within names s) : GoodFrame (only names) s := by
  obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨accepts_sound h,fun _ mem => accepts_sound (List.all_eq_true.mp hs _ mem)⟩

private theorem preserved {m I s} (ok : Invariant.check I m) (h : GoodFrame I s)
    (x : Nat × Ordinary.Event) :
    Ordinary.call m.runtime s x = Ordinary.call (guardI I m).runtime s x ∧
    ∀ o t, Ordinary.call m.runtime s x = some (o,t) → GoodFrame I t := by
  have law := turn_eq ok s h x.1 x.2
  refine ⟨congrArg (Option.map Ordinary.observe) law.1,?_⟩
  intro o t call
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp call
  rw [← show v.frame = t from (Prod.mk.inj eq).2]
  exact law.2 v hv

/-- The proposal algorithm is irrelevant to soundness. A missing root,
    missed undo record or outgoing commit prevents the premises. -/
theorem safe {m n rows names s} (ok : verify m n rows names) (root : acceptsRoot rows names s) :
    FrameMap.Safe m.runtime n.runtime (Coordinates.apply (Representation.forward rows))
      (fun _ => True) s := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,eq⟩ := ok
  let f := Coordinates.apply (Representation.forward rows)
  let R := fun u => GoodFrame (only names) u ∧
    GoodFrame (only (target rows names)) (Simulation.frame f u)
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp root
  refine ⟨R,⟨good l,good r⟩,?_⟩
  intro u hu
  obtain ⟨_,base,holds⟩ := FrameMap.structural (Representation.agrees eq) u
  refine ⟨(holds u base).1,?_⟩
  intro x _
  have left := preserved a hu.1 x
  have right := preserved b hu.2 x
  have both : Ordinary.call n.runtime (Simulation.frame f u) x =
      (Ordinary.call m.runtime u x).map (FrameMap.project f) := by
    rw [left.1,right.1]
    exact ((holds u base).2 x trivial).1
  refine ⟨both,?_⟩
  intro o t call
  rw [call,Option.map_some] at both
  exact ⟨left.2 o t call,right.2 _ _ both⟩

end Fox.Migration.LiveStages
