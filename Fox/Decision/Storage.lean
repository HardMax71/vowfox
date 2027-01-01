import Fox.Decision.Traversal

/- Bool labels a predicate in the core language. Source-level Boolean
   fields have already been lowered before the schema reader runs. -/
namespace Fox.Nominal

def Stored (fs : Fields) : Prop := ∀ f, (f,"Bool") ∉ fs

structure Storage (m : SchemaSet) : Prop where
  reserved : m.types.lookup "Bool" = none
  fixed : Stored m.fixed
  states : ∀ tag fs, (tag,fs) ∈ m.states → Stored fs
  events : ∀ tag fs, (tag,fs) ∈ m.events → Stored fs
  sinks : ∀ tag fs, (tag,fs) ∈ m.sinks → Stored fs

private theorem read {types : Table Domain} {n fs}
    (reserved : types.lookup "Bool" = none) (ok : Fields.read types n = .ok fs) :
    Stored fs := by
  simp only [Fields.read,bind_pure] at ok
  apply Check.loop Stored (by simp [Stored]) ok
  intro f prior result ht step
  obtain ⟨_,found,step⟩ := Check.bind_ok step
  obtain ⟨_,added,step⟩ := Check.bind_ok step
  cases step
  have ne : f.word 2 ≠ "Bool" := by
    intro eq
    simp [lookup,eq,reserved] at found
  rw [Check.inserted added]
  simpa [ForInStep.value,Stored,Ne.symm ne] using ht

private theorem extend {schema more : Schema} {n k fs}
    (old : ∀ tag row, (tag,row) ∈ schema → Stored row)
    (ok : insert n schema k fs = .ok more) (new : Stored fs) :
    ∀ tag row, (tag,row) ∈ more → Stored row := by
  rw [Check.inserted ok]
  intro tag row mem
  rcases List.mem_append.mp mem with h | h
  · exact old _ _ h
  · cases List.mem_singleton.mp h
    exact new

theorem schemas_storage {unit : Node} {m : SchemaSet} (ok : schemas unit = .ok m) :
    Storage m := by
  unfold schemas at ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨decls,types,ok⟩ := Check.bind_ok ok
  have hd : Storage decls := by
    apply Check.loop Storage (by constructor <;> simp [Stored]) types
    intro n old result h step
    dsimp only at step
    split at step
    case h_4 => cases step; exact h
    case' h_3 =>
      obtain ⟨_,_,step⟩ := Check.bind_ok step
      obtain ⟨_,_,step⟩ := Check.bind_ok step
    all_goals
      obtain ⟨_,test,step⟩ := Check.bind_ok step
      obtain ⟨_,added,step⟩ := Check.bind_ok step
      cases step
      refine ⟨?_,h.fixed,h.states,h.events,h.sinks⟩
      have ne : n.word 1 ≠ "Bool" := by simpa using Check.ensured test
      simp [ForInStep.value,Check.inserted added,List.lookup_append,h.reserved,Ne.symm ne]
  obtain ⟨ports,loop,ok⟩ := Check.bind_ok ok
  have hp : Storage ports.1 := by
    apply Check.loop (fun p => Storage p.1) hd loop
    intro n prior result h step
    dsimp only at step
    split at step
    · obtain ⟨_,_,step⟩ := Check.bind_ok step
      obtain ⟨_,variants,step⟩ := Check.bind_ok step
      cases step
      apply Check.loop Storage h variants
      intro v old r inv item
      obtain ⟨_,fields,item⟩ := Check.bind_ok item
      have fs := read inv.reserved fields
      split at item <;> obtain ⟨_,added,item⟩ := Check.bind_ok item <;> cases item
      · exact ⟨inv.reserved,inv.fixed,inv.states,extend inv.events added fs,inv.sinks⟩
      · exact ⟨inv.reserved,inv.fixed,inv.states,inv.events,extend inv.sinks added fs⟩
    · cases step; exact h
  obtain ⟨_,_,ok⟩ := Check.bind_ok ok
  obtain ⟨_,fields,ok⟩ := Check.bind_ok ok
  simp only [bind_pure] at ok
  refine Check.loop Storage ?_ ok ?_
  · exact ⟨hp.reserved,read hp.reserved fields,hp.states,hp.events,hp.sinks⟩
  intro v old result h step
  obtain ⟨_,values,step⟩ := Check.bind_ok step
  obtain ⟨_,_,step⟩ := Check.bind_ok step
  obtain ⟨_,added,step⟩ := Check.bind_ok step
  cases step
  exact ⟨h.reserved,h.fixed,extend h.states added (fun f mem =>
    (List.mem_append.mp mem).elim (h.fixed f) (read h.reserved values f)),h.events,h.sinks⟩

end Fox.Nominal
