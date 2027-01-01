import Fox.Migration.FrameMap
import Fox.Equivalence.Invariant

/- A record satisfying the source invariant can drive both runtimes.
   Package it as a subtype so the existing command simulation handles
   expiry, undo and all the timing cases without another turn proof. -/
namespace Fox.Migration.Restricted
open Fox.Equivalence Fox.Equivalence.Invariant Fox.Runtime Simulation

abbrev Domain (I : String → List Expr) := {s : Record // Good I s}

variable {I : String → List Expr} {m n : Program} {f : FrameMap.Map}

private def restrict (ok : check I m) : Machine (Domain I) Record Record where
  run s e :=
    match h : decideStep m s.val e with
    | .error _ => none
    | .ok (.reject c) => some (.reject c)
    | .ok (.commit t w) => some (.commit ⟨t,stable ok s.property h⟩ w)
  reversible s e := m.runtime.reversible s.val e
  sameStage s t := m.runtime.sameStage s.val t.val
  canUndo := m.runtime.canUndo
  delay s := m.runtime.delay s.val
  internal := m.runtime.internal
  expiry := m.runtime.expiry

private theorem left (ok : check I m) :
    Agrees (restrict ok) m.runtime Subtype.val id where
  run s e := by
    change (decideStep m s.val e).toOption = _
    simp only [restrict]
    split <;> rename_i eq <;> exact congrArg Except.toOption eq
  reversible _ _ := rfl
  stage _ _ := rfl
  canUndo := rfl
  delay _ := rfl
  internal _ := rfl
  expiry := rfl

structure On (I : String → List Expr) (m n : Program) (f : FrameMap.Map) : Prop where
  run : ∀ s e, Good I s →
    n.runtime.run (f s) e = (m.runtime.run s e).map (answer f)
  rev : ∀ s e, Good I s → n.runtime.reversible (f s) e = m.runtime.reversible s e
  stage : ∀ s t, Good I s → Good I t → n.runtime.sameStage (f s) (f t) = m.runtime.sameStage s t
  undo : n.runtime.canUndo = m.runtime.canUndo
  clock : ∀ s, Good I s → n.runtime.delay (f s) = m.runtime.delay s

private theorem right (ok : check I m) (law : On I m n f) :
    Agrees (restrict ok) n.runtime (f ∘ Subtype.val) id where
  run s e := by
    rw [Function.comp_apply,law.run _ _ s.property,(left ok).run s e]
    rw [Option.map_map]
    apply Option.map_congr
    intro a _
    cases a <;> rfl
  reversible s e := law.rev _ e s.property
  stage s t := law.stage _ _ s.property t.property
  canUndo := law.undo
  delay s := law.clock _ s.property
  internal _ := rfl
  expiry := rfl

private theorem compose {S : Type} (g : S → Record) (f : FrameMap.Map) (s : Frame S) :
    frame (f ∘ g) s = frame f (frame g s) := by
  simp [frame,List.map_map]

theorem safe (ok : check I m) (law : On I m n f) {s} (root : GoodFrame I s) :
    FrameMap.Safe m.runtime n.runtime f (fun _ => True) s := by
  refine ⟨GoodFrame I,root,fun u hu => ⟨(law.clock _ hu.1).symm,?_⟩⟩
  rintro ⟨age,i⟩ _
  refine ⟨?_,?_⟩
  · let t : Frame (Domain I) := ⟨⟨u.current,hu.1⟩,u.stack.attach.map fun a => ⟨a.val,hu.2 _ a.property⟩⟩
    have back : frame Subtype.val t = u := by
      simp [t,frame,List.map_map,Function.comp_def]
    have a := command_turn (left ok) {frame := t} age i
    have b := command_turn (right ok law) {frame := t} age i
    have same : input id i = i := by cases i <;> rfl
    simp only [same,store,back,compose] at a b
    unfold Ordinary.call
    rw [a,b]
    simp only [Option.map_map]
    apply Option.map_congr
    intro t _
    have map : answer (W := Record) (f ∘ @Subtype.val Record (Good I)) = answer f ∘ answer Subtype.val := by
      funext a
      cases a <;> rfl
    simp only [Function.comp_apply,Ordinary.observe,batch,FrameMap.project,FrameMap.reply,
      map,List.map_map,compose]
  · intro o t call
    obtain ⟨x,turn,eq⟩ := Option.map_eq_some_iff.mp call
    rw [← show x.frame = t from (Prod.mk.inj eq).2]
    exact (turn_eq ok u hu age i).2 x turn

end Fox.Migration.Restricted
