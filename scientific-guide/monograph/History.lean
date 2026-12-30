import Migration

/- A trace begins at the actual fresh record and contains only turns of this
   program. Imported or externally edited records require their own premise. -/
namespace MonitorHistory
open ClockModel Fox ClockStudy

def finalRecord (q : Record) : List Answer → Record
  | [] => q
  | a :: as => finalRecord (a.after q) as

def refusedOnly : List Answer → Prop
  | [] => True
  | .reject _ :: as => refusedOnly as
  | .commit _ _ :: _ => False

theorem stored (s : State) : (row s).tag ≠ "fresh" := by
  cases s with
  | live p _ => cases p <;> decide +revert
  | _ => decide

/-- Refusal preserves the tag. A commit always installs an ordinary row. -/
theorem tagHistory (es : List Request) (s : State) (q : Record) :
    (finalRecord q (expected row s es)).tag = "fresh" ↔
      q.tag = "fresh" ∧ refusedOnly (expected row s es) := by
  induction es generalizing s q with
  | nil => simp [expected, finalRecord, refusedOnly]
  | cons e es ih =>
    rw [expected, finalRecord, ih]
    unfold answer
    cases step s e with
    | none => rfl
    | some z =>
      rcases z with ⟨_, t⟩
      simp [Result.after, stored, refusedOnly]

theorem result :
    Generated.inputLines.map (String.intercalate "\n") = [ClockStudy.sourceText] ∧
    Parser.DerivedFiles Generated.inputLines Generated.parsed ∧
    ∃ p, Source.exampleProgram Generated.parsed = .ok p ∧ Correct p ∧
      ∀ es : List Request, ∃ answers,
        run p (bare "fresh") (es.map port) = .ok answers ∧
        ((finalRecord (bare "fresh") answers).tag = "fresh" ↔ refusedOnly answers) := by
  obtain ⟨src, parsed, p, compiled, correct, fp⟩ := ClockStudy.result
  refine ⟨src, parsed, p, compiled, correct, fun es =>
    ⟨_, fp initial _ (.inr ⟨rfl, rfl⟩) es, ?_⟩⟩
  rw [tagHistory]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

#print axioms result
end MonitorHistory
