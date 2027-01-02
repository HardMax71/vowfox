import Fox.Recorded.Fields.Proof
import Fox.Portable.OrdinaryProof

namespace Fox.CLI.Reply
open Recorded

variable {p : DecisionPolicy} {keys : Keys} {fs : Fields} {vs : Values}

-- Membership is stable when another record contributes more keys.
-- Faithfulness turns it into a first-match lookup at the point of use.
def Spelled (keys : Keys) (n : Int) : Prop :=
  ∃ path text q, quotedKey path text = .ok q ∧ keyValue q = n ∧ (n,q) ∈ keys

def Cell (m : Program) (keys : Keys) (f : String × String) (v : String × Expr) : Prop :=
  ∃ n d, v = (f.1,.num n) ∧ m.types.lookup f.2 = some d ∧ d.Contains n ∧
    (d = .key → Spelled keys n)

abbrev Row (m : Program) (keys : Keys) := List.Forall₂ (Cell m keys)

theorem extend {m keys'} (row : Row m keys fs vs) (more : keys ⊆ keys') :
    Row m keys' fs vs := by
  refine row.imp ?_
  rintro f v ⟨n,d,eq,dom,valid,spell⟩
  refine ⟨n,d,eq,dom,valid,fun key => ?_⟩
  obtain ⟨path,s,q,ok,val,mem⟩ := spell key
  exact ⟨path,s,q,ok,val,more mem⟩

-- Include each quoted spelling with its decoded value, even for
-- transient events that are never copied into the saved state.
theorem read_row {types m tag raw schema path prior r}
    (read : (codec types m).read prior schema tag raw path = .ok (r,keys)) :
    prior ⊆ keys ∧ r.tag = tag ∧ ∃ fs, schema.lookup tag = some fs ∧ Row m keys fs r.fields := by
  obtain ⟨fs,_,ws,decl,_,_,each,res⟩ := Codec.read_iff.mp read
  cases res
  refine ⟨List.subset_append_right ..,rfl,fs,decl,?_⟩
  suffices ∀ xs vs, Codec.Reads (codec types m) tag raw path.isSome xs vs → vs ⊆ ws →
      Row m (Codec.added ws ++ prior) xs (Codec.arguments xs vs) from
    this _ _ each (List.Subset.refl _)
  intro xs
  induction xs with
  | nil => intro vs _ _; exact .nil
  | cons f xs ih =>
    rintro (_ | ⟨v,vs⟩) input sub
    · contradiction
    have one := input.1
    have rest := input.2
    refine .cons ?_ (ih vs rest (List.Subset.trans (List.subset_cons_self ..) sub))
    obtain ⟨_,d,_,dom,_,valid⟩ := one
    refine ⟨v.number,d,rfl,dom,valid,fun key => ?_⟩
    obtain ⟨_,s,q,_,_,quoted,rfl⟩ := Codec.AtField.key input.1 (dom.trans (congrArg some key))
    exact ⟨_,s,q,quoted,rfl,List.mem_append_left _ (List.mem_reverse.mpr
      (List.mem_filterMap.mpr ⟨_,sub List.mem_cons_self,rfl⟩))⟩

def State (m : Program) (keys : Keys) (s : Record) :=
  ∃ fs, m.states.lookup s.tag = some fs ∧ Row m keys fs s.fields ∧
    (m.inv s.tag).holds (s.assignment "state")

def Saved (p : DecisionPolicy) (keys : Keys) (f : Frame Record) :=
  State p.program keys f.current ∧ ∀ s ∈ f.stack, p.machine.canUndo ∧ State p.program keys s

theorem State.extend {m s more} (h : State m keys s) (sub : keys ⊆ more) : State m more s := by
  obtain ⟨_,decl,row,inv⟩ := h
  exact ⟨_,decl,Reply.extend row sub,inv⟩

theorem Saved.extend {f more} (h : Saved p keys f) (sub : keys ⊆ more) : Saved p more f :=
  ⟨h.1.extend sub,fun r mem => ⟨(h.2 r mem).1,(h.2 r mem).2.extend sub⟩⟩

private theorem state_read {m types name fields path prior s}
    (ok : stateOf m types prior name fields path = .ok (s,keys))
    (faithful : Codec.Faithful prior) : Codec.Faithful keys ∧ prior ⊆ keys ∧ State m keys s := by
  unfold stateOf at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨⟨r,now⟩,read,ok⟩ := Check.bind_ok ok
  split at ok
  · rename_i inv
    cases ok
    unfold decodeFields messageAt at read
    refine ⟨Codec.faithful read faithful,?_⟩
    obtain ⟨sub,tag,fs,decl,row⟩ := read_row read
    subst name
    exact ⟨sub,_,decl,row,inv⟩
  · contradiction

theorem saved {data frame} (ok : FrameData.decode data p = .ok (frame,keys)) :
    Codec.Faithful keys ∧ Saved p keys frame := by
  unfold FrameData.decode at ok
  obtain ⟨⟨s,seen⟩,current,ok⟩ := Check.bind_ok ok
  obtain ⟨⟨_,_⟩,loop,ok⟩ := Check.bind_ok ok
  cases ok
  rw [← Array.forIn_toList] at loop
  obtain ⟨faithful,_,state⟩ := state_read current (by simp [Codec.Faithful])
  apply Check.loop (fun pair => Codec.Faithful pair.1 ∧ Saved p pair.1 ⟨s,pair.2.toList⟩)
    ⟨faithful,state,by simp⟩ loop
  intro entry b t h step
  dsimp only [FrameData.restore] at step
  split at step
  · rename_i undo
    obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨_,_,step⟩ := Check.bind_ok step
    obtain ⟨⟨prev,more⟩,read,step⟩ := Check.bind_ok step
    cases step
    obtain ⟨now,sub,prior⟩ := state_read read h.1
    have old := h.2.extend sub
    refine ⟨now,old.1,fun r mem => ?_⟩
    change r ∈ (b.2.push prev).toList at mem
    rw [Array.toList_push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev | rfl
    · exact old.2 _ prev
    · exact ⟨undo,prior⟩
  · contradiction

def Event (m : Program) (keys : Keys) (e : Record) :=
  Row m keys ((m.events.lookup e.tag).getD []) e.fields

end Fox.CLI.Reply
