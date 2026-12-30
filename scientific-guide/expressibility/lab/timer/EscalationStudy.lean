import RuntimeStudy
import Study_Escalation
import Fox.Application.Interpret

namespace EscalationStudy
open Generated Fox

set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

def sourceText := include_str "escalation.fox"
def delays : List (String × Nat) := [("Waiting",2),("Escalated",4)]

theorem bounded (p : Program) (h : p.timers = delays) :
    RuntimeStudy.Bounded p.runtime 4 := by
  intro s d someDelay
  change p.timers.lookup s.tag = some d at someDelay
  obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp someDelay
  have member : (s.tag,d) ∈ p.timers := by rw [parts]; simp
  rw [h] at member
  simp [delays] at member
  rcases member with h | h <;> omega

/-- All timed turns of the program compiled from the supplied source.
    Absolute time and command bookkeeping are hidden at this boundary. -/
theorem result :
    inputLines.map (String.intercalate "\n") = [sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ p, Source.exampleProgram parsed = .ok p ∧ Correct p ∧ p.timers = delays ∧
      ∀ xs store, store.entered ≤ store.clock →
        RuntimeStudy.abstractRun p.runtime 4 store.frame (TurnTime.cap 4 (store.clock - store.entered))
          (xs.map (fun x => (TurnTime.cap 4 x.1,x.2))) =
        RuntimeStudy.concrete p.runtime 4 store xs := by
  refine ⟨by decide +kernel,sourceDerived,?_⟩
  have facts : (Source.exampleProgram parsed).toOption.map
      (fun p => (p.timers,generateVCs p)) = some (delays,generateVCs typedProgram) := by
    decide +kernel
  cases compile : Source.exampleProgram parsed with
  | error msg => simp [compile,Except.toOption] at facts
  | ok p =>
    simp only [compile,Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at facts
    refine ⟨p,rfl,verification_sound _ ?_,facts.1, RuntimeStudy.words _ _ (bounded p facts.1)⟩
    rw [facts.2]
    exact (AllSatisfied.append.mp evidence).1

#print axioms result
end EscalationStudy
