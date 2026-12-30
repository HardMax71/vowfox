import Imported

/- Keep the upstream observation and the actual intake decision correlated.
   No determinism assumption on the producer. -/
namespace Splice
open Imported Fox Tables Realize Minimum Boundary Generated Workflow.Approval
open Compare
variable {P : Type}

def joinRun (produce : P → Intake → Prop) (bill : Intake → Word → List Visible → Prop)
    (u : P) (events : Word) (replies : List Visible) :=
  ∃ t, produce u t ∧ bill t events replies

def spec (t : Intake) (z : Word) (v : List Visible) :=
  specification.trace (initial t) z = v

def impl (m : Program) (t : Intake) (z : Word) (v : List Visible) :=
  (run m (bare (entry t)) z).map (List.map observe) = .ok v

theorem composition :
    inputLines.map (String.intercalate "\n") = [Invoice.sourceText] ∧
    Parser.DerivedFiles inputLines parsed ∧
    ∃ m, Source.exampleProgram parsed = .ok m ∧ Correct m ∧
      ∀ (P : Type) (produce : P → Intake → Prop) u z v, Good events z →
        (joinRun produce (impl m) u z v ↔ joinRun produce spec u z v) := by
  obtain ⟨text,parsed,_,_,_,_,m,source,ok,eq⟩ := Imported.result
  refine ⟨text,parsed,m,source,ok,?_⟩
  intro P produce u z v valid
  simp only [joinRun,impl,spec,eq _ z valid,Except.ok.injEq]

def flip : Intake → Intake
  | .draft => .endorsed
  | .endorsed => .draft

def swapped (t : Intake) := spec (flip t)

theorem lost_correlation :
    (∀ z v, (∃ t, swapped t z v) ↔ (∃ t, spec t z v)) ∧
    ∃ u v, joinRun Eq swapped u probe v ∧ ¬joinRun Eq spec u probe v := by
  constructor
  · intro z v
    constructor
    · rintro ⟨t,h⟩
      exact ⟨flip t,h⟩
    · rintro ⟨t,h⟩
      exact ⟨flip t,by cases t <;> exact h⟩
  · refine ⟨.draft,_,⟨.draft,rfl,show swapped .draft probe _ from contrast.2⟩,?_⟩
    rintro ⟨t,rfl,h⟩
    unfold spec at h
    rw [contrast.1] at h
    contradiction

#print axioms composition
#print axioms lost_correlation
end Splice
