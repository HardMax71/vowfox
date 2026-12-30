import Study_Inferred

import ClockModel

namespace InferredStudy
open Generated Fox ClockModel

set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

def tag : Phase → String
  | .A => "R0"
  | .B => "R4"
  | .I => "R3"
  | .F => "R2"
  | .G => "R5"

def row : State → Record
  | .met => bare "R1"
  | .miss => bare "R6"
  | .live p n => ⟨tag p, [("left", .num (Int.ofNat (n.val + 1)))]⟩

theorem decision (s : State) (e : Request) :
    decideStep typedProgram (row s) (port e) = .ok (answer row s e) := by
  suffices h : (decideStep typedProgram (row s) (port e)).toOption = some (answer row s e) by
    cases he : decideStep typedProgram (row s) (port e) <;> simp [he,Except.toOption] at h ⊢
    exact h
  cases s with
  | met | miss => cases e <;> rfl
  | live p n =>
    revert n
    cases p <;> cases e <;> decide +kernel

theorem opening (e : Request) :
    decideStep typedProgram (bare "fresh") (port e) = .ok (answer row initial e) := by
  cases e <;> rfl

def sourceText := include_str "../inferred.fox"

theorem result :
    inputLines.map (String.intercalate "\n") = [sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ p, Source.exampleProgram parsed = .ok p ∧ Correct p ∧
      ∀ (s : State) (x : Record), represents row s x → ∀ es : List Request,
        run p x (es.map port) = .ok (expected row s es) := by
  refine ⟨by decide +kernel,sourceDerived,?_⟩
  have facts : (Source.exampleProgram parsed).toOption.map
      (fun p => (p.routes,generateVCs p)) = some (typedProgram.routes,generateVCs typedProgram) := by
    decide +kernel
  cases compile : Source.exampleProgram parsed with
  | error msg => simp [compile,Except.toOption] at facts
  | ok p =>
    simp only [compile,Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at facts
    refine ⟨p,rfl,verification_sound _ ?_,words row typedProgram decision opening p facts.1⟩
    rw [facts.2]
    exact (AllSatisfied.append.mp evidence).1

#print axioms decision
#print axioms opening
#print axioms result
end InferredStudy
