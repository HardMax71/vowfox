import Refinement
import ClockStudy

namespace ClockRefinement
open Fox ClockModel ClockStudy Refinement
abbrev Reply := Except String (List Record)

/-- Business outputs do not expose stored records. -/
def requires (s : State) (e : Request) (o : Reply) (t : State) : Prop :=
  o = visible (answer (fun _ => bare "") s e) ∧ t = nextState s e

/-- Run one turn with the released decision semantics. A failed
    evaluation returns none, which cannot satisfy a prescribed turn. -/
def implementation (p : Program) (x : Record) (e : Request) : Option (Reply × Record) :=
  (decideStep p x (port e)).toOption.map (fun a => (visible a, a.after x))

theorem result :
    Generated.inputLines.map (String.intercalate "\n") = [ClockStudy.sourceText] ∧
    Parser.DerivedFiles Generated.inputLines Generated.parsed ∧
    ∃ p, Source.exampleProgram Generated.parsed = .ok p ∧ Correct p ∧
      Exact requires (implementation p) (represents row) := by
  obtain ⟨src, parsed, p, compiled, correct, fp⟩ := ClockStudy.result
  refine ⟨src, parsed, p, compiled, correct, (criterion _ _ _).mpr ?_⟩
  refine ⟨represents row, fun _ _ h => h, ?_⟩
  intro s x sx e o t edge
  obtain ⟨rfl,rfl⟩ := edge
  refine ⟨_, ?_, preserves row s x sx e⟩
  have stepEq : decideStep p x (port e) = .ok (answer row s e) := by
    have h := fp s x sx [e]
    cases a : decideStep p x (port e) <;>
      simp [run,expected,a,Bind.bind,Except.bind,Pure.pure,Except.pure] at h ⊢
    exact h
  rw [implementation, stepEq]
  unfold answer
  cases ClockModel.step s e <;> rfl

#print axioms result
end ClockRefinement
