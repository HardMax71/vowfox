import Fox.CLI.LiveLayout.Resume
import Fox.ExtensionProof

namespace Fox.CLI.LiveLayout
open Lean (Json)
open Recorded Fox.Migration Fox.Equivalence FrameMap

-- Report construction runs in IO. Require the exact link to the
-- compiled snapshot, even when two programs have the same name.
structure Verified (r : Report) : Prop where
  compiled : r.snapshot.compile = .ok r.program
  correct : Correct r.program

theorem Verified.ofCertificate {r : Report} {doc deps m h qs}
    (compiled : r.snapshot.compile = .ok r.program)
    (parsed : r.snapshot.trees = .ok (doc,deps))
    (bound : (Source.bindTrees (doc :: deps)).toOption = some (Source.executionImage m,h,qs))
    (verified : Correct m) : Verified r := by
  obtain ⟨_,built,_,correct⟩ := Plan.compiled_correct bound verified
  refine ⟨compiled,?_⟩
  simp only [Snapshot.compile,Snapshot.resolve,parsed,Bind.bind,Except.bind] at compiled
  rw [Source.exampleProgram] at built
  cases Except.ok.inj (built.symm.trans compiled)
  exact correct

theorem Verified.prepared {r : Report} {p} (proof : Verified r)
    (made : prepareDecision r = .ok p) : Reply.Checked (runtime p) := by
  obtain ⟨_,_,built⟩ := Check.bind_ok proof.compiled
  simp only [prepareDecision] at made
  split at made
  · contradiction
  obtain ⟨_,_,made⟩ := Check.bind_ok made
  obtain ⟨rfl,layout⟩ := Reply.ordinary_ok made
  exact ⟨rfl,proof.correct,Nominal.compiled built,layout⟩

-- Start with a saved JSON row. Every later call reads only the state,
-- fields, stack and age in the preceding reply. An error stops the fold.
def submit (p : DecisionPolicy) (prior : Check Json) (request : Nat × Json) : Check Json := do
  let previous ← prior
  let data ← frameData previous
  let age : Nat ← readAs previous "ageMs"
  (packed p).decide (data.request (age + request.1) request.2)

-- A failed request and a business refusal are different. A refusal
-- returns a new saved row and the caller can continue from it.
def Correspond (a b : DecisionPolicy) (f : Map) : Check Json → Check Json → Prop
  | .error l,.error r => l = r
  | .ok x,.ok y =>
    ∃ (age : Nat), ∃ l r s lk rk, readAs x "ageMs" = .ok age ∧ readAs y "ageMs" = .ok age ∧
      frameData x = .ok l ∧ frameData y = .ok r ∧ Related a b f s l r lk rk
  | _,_ => False

variable {a b : DecisionPolicy} {f : Map} {x y : Check Json}

theorem Correspond.next (h : Correspond a b f x y)
    (old : Reply.Checked (runtime a)) (new : Reply.Checked (runtime b)) (request : Nat × Json) :
    Correspond a b f (LiveLayout.submit a x request) (LiveLayout.submit b y request) := by
  cases x <;> cases y <;> try contradiction
  case error.error => exact h
  obtain ⟨age,l,r,s,lk,rk,left,right,lData,rData,rel⟩ := h
  simp only [LiveLayout.submit,Bind.bind,Except.bind,lData,rData,left,right]
  cases read : (runtime a).decoder.read [] request.2 with
  | error why =>
    obtain ⟨u,v⟩ := rel.invalid read (age + request.1) false
    rw [u,v]
    rfl
  | ok e =>
    cases run : Runtime.turn a.program.runtime {frame := s} (age + request.1) e.input with
    | none =>
      have other := rel.turns read (age + request.1)
      rw [run] at other
      rw [packed_turn rel.prior,packed_turn rel.current,← DecisionPolicy.decoder_eq rel.same,
        EventDecoder.append _ lk,EventDecoder.append _ rk,read]
      simp only [Except.map,Bind.bind,Except.bind,DecodedEvent.withKeys,run,other,Option.map_none]
      rfl
    | some t =>
      obtain ⟨_,_,u,v,_,_,one,two,_,_,_,_,first,second,next⟩ := rel.step read run old new
      rw [u,v]
      exact ⟨_,_,_,_,_,_,one,two,first,second,next⟩

theorem Correspond.replay (h : Correspond a b f x y)
    (old : Reply.Checked (runtime a)) (new : Reply.Checked (runtime b))
    (requests : List (Nat × Json)) :
    Correspond a b f (requests.foldl (submit a) x) (requests.foldl (submit b) y) :=
  List.foldl_rel h fun request _ _ _ paired => paired.next old new request

-- Use the same map for the entire supplied roster. The source rows
-- come from the current export and the target rows from the printed offer.
def Continues (a b : DecisionPolicy) (q : LiveReview.Request) (o : LiveReview.Offer) : Prop :=
  ∃ (rows : Table Json) (f : Map), replacement o.replacement = .ok rows ∧
    (rows.map Prod.fst).Perm q.ids ∧
    ∀ id ∈ q.ids, ∃ (inputs : List Json) (entry saved item : Json),
      readAs q.current "rows" = .ok (inputs : List Json) ∧ entry ∈ inputs ∧
      readAs entry "caseId" = .ok id ∧ entry.getObjVal? "saved" = .ok saved ∧
      rows.lookup id = some item ∧
      ∀ requests : List (Nat × Json),
        Correspond a b f (requests.foldl (submit a) (.ok saved)) (requests.foldl (submit b) (.ok item))

theorem Resumes.continues {q o} (h : Resumes a b q o)
    (old : Reply.Checked (runtime a)) (new : Reply.Checked (runtime b)) : Continues a b q o := by
  obtain ⟨rows,f,found,ids,cases⟩ := h
  refine ⟨rows,f,found,ids,fun id member => ?_⟩
  obtain ⟨inputs,entry,saved,item,s,l,r,arr,mem,name,data,hit,prior,current,ld,rd,_,related⟩ :=
    cases id member
  have start : Correspond a b f (.ok saved) (.ok item) :=
    ⟨s.age,l,r,s.frame,s.keys,s.keys,(read_valid prior).2.1,(read_valid current).2.1,ld,rd,related⟩
  exact ⟨inputs,entry,saved,item,arr,mem,name,data,hit,start.replay old new⟩

theorem eligible_replay {left right : Report} {raw source compared file}
    (old : Verified left) (new : Verified right)
    (v : LiveReview.Verdict (Approved (.inl left) (.inl right) raw source))
    (visible : LiveReview.Eligible ((v.result compared).command "migrate" file)) :
    ∃ o q a b, LiveReview.Printed ((v.result compared).command "migrate" file) o ∧
      LiveReview.request raw = .ok q ∧ prepareDecision left = .ok a ∧ prepareDecision right = .ok b ∧
      Continues a b q o := by
  obtain ⟨o,q,a,b,printed,req,first,second,resumes⟩ := eligible_calls v visible
  exact ⟨o,q,a,b,printed,req,first,second,
    resumes.continues (old.prepared first) (new.prepared second)⟩

end Fox.CLI.LiveLayout
