import Fox.Portable.Attach

/- The post in the returned journal is related to Journal.submit itself.
   Replay establishes consistency. An imported checkpoint needs an honest
   prior, since loading a syntactically valid snapshot cannot establish its past. -/
namespace Fox.Portable.JournalProof
open CLI Recorded Receipts
open Lean (Json)
open Journal (Book Consistent Spec)

variable {p : DecisionPolicy} {j : Spec} {prior : Prior Scope} {b t : Book} {old : Keys}

/-- Unscoped and scoped histories must replay in full. -/
def Loaded (p : DecisionPolicy) (j : Spec) (prior : Prior Scope) (b : Book) (keys : Keys) : Prop :=
  match prior with
  | .history rows _ =>
    ∃ xs, posts p rows = .ok (xs,keys) ∧ restore (accept p.program j) {} xs = .ok b
  | .checkpoint owner out => load p j owner out = .ok (b,keys)

def Honest (m : Program) (j : Spec) (prior : Prior Scope) (b : Book) : Prop :=
  match prior with
  | .history .. => True
  | .checkpoint .. => Consistent m j b

private theorem loaded (read : priorBook p j prior = .ok (b,old)) :
    Loaded p j prior b old := by
  cases prior with
  | history rows owner =>
    obtain ⟨⟨xs,keys⟩,data,rest⟩ := bind_ok read
    obtain ⟨book,replayed,done⟩ := bind_ok rest
    cases Except.ok.inj done
    exact ⟨xs,data,replayed⟩
  | checkpoint => exact read

theorem Loaded.consistent (read : Loaded p j prior b old)
    (honest : Honest p.program j prior b) : Consistent p.program j b := by
  cases prior with
  | history =>
    obtain ⟨_,_,replayed⟩ := read
    exact Receipts.consistent replayed
  | checkpoint => exact honest

def commits : Answer → Bool
  | .reject _ => false
  | .commit .. => true

/-- A refusal keeps the old book, even for an imported checkpoint whose
    provenance is unknown. A commitment records the exact post once. -/
def RecordedPost (b : Book) (x : Receipts.Post) (answer : Answer) (t : Book) : Prop :=
  match answer with
  | .reject _ => t = b
  | .commit state _ =>
    t.state = state ∧ t.accepted = (x.id,(x.revision,x.command)) :: b.accepted

private theorem recorded {m : Program} {x : Receipts.Post} {answer : Answer}
    (ok : Journal.submit m j b x.id x.revision x.command = .ok (answer,t)) :
    RecordedPost b x answer t := by
  simp only [Journal.submit] at ok
  split at ok <;> try (cases ok; rfl)
  split at ok <;> try (cases ok; rfl)
  split at ok <;> try (cases ok; rfl)
  split at ok <;> try contradiction
  · cases ok; rfl
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl⟩

def Result (p : DecisionPolicy) (j : Spec) (source : String) (raw reply : Json) : Prop :=
  ∃ prior row b old x keys answer t base,
    priorOf raw (scopeOf source) = .ok prior ∧
    currentRow raw ["id","revision","event"] = .ok row ∧
    Loaded p j prior b old ∧
    decode p row old = .ok (x,keys) ∧
    Journal.wellFormed p.program x.command ∧
    Journal.submit p.program j b x.id x.revision x.command = .ok (answer,t) ∧
    RecordedPost b x answer t ∧
    (Honest p.program j prior b → Consistent p.program j b ∧ Consistent p.program j t) ∧
    render p keys answer t = .ok base ∧
    prior.Delivered row base (commits answer) (load p j)
      (t,if commits answer then keys else old) reply

theorem decide_sound {source raw reply}
    (ok : (Policy.journal p j source).decide raw = .ok reply) : Result p j source raw reply := by
  change call p j source raw = .ok reply at ok
  obtain ⟨_,_,h⟩ := bind_ok ok
  obtain ⟨prior,identified,h⟩ := bind_ok h
  obtain ⟨row,input,h⟩ := bind_ok h
  obtain ⟨turn,step,attached⟩ := bind_ok h
  obtain ⟨⟨b,old⟩,read,h⟩ := bind_ok step
  obtain ⟨⟨x,keys⟩,decoded,h⟩ := bind_ok h
  obtain ⟨⟨answer,t⟩,checked,h⟩ := bind_ok h
  obtain ⟨base,rendered,done⟩ := bind_ok h
  have before := loaded read
  have valid : Journal.wellFormed p.program x.command := by
    unfold Receipts.submit Journal.submitChecked at checked
    split at checked
    · assumption
    · contradiction
  have submitted : Journal.submit p.program j b x.id x.revision x.command = .ok (answer,t) := by
    simpa only [Receipts.submit,Journal.submitChecked,valid,ite_true] using checked
  have saved := recorded submitted
  refine ⟨prior,row,b,old,x,keys,answer,t,base,identified,input,before,decoded,valid,
    submitted,saved,?_,rendered,?_⟩
  · intro honest
    have sound := before.consistent honest
    exact ⟨sound,(Journal.checked_sound sound checked).1⟩
  cases answer with
  | reject =>
    cases Except.ok.inj done
    refine Prior.delivered attached (fun _ _ h => load_save h) ?_
    intro owner value eq _
    subst prior
    change t = b at saved
    subst t
    exact read
  | commit =>
    cases Except.ok.inj done
    exact Prior.delivered attached (fun _ _ h => load_save h) (by simp [commits])

end Fox.Portable.JournalProof
