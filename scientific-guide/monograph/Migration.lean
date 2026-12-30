import Released

namespace Migration
open ClockModel Identification Released

/-- All cases are in scope. The importer sees only a value of type O.
    O should consist of possible observations, or allow arbitrary defaults
    for the impossible ones. Target validity is a separate premise. -/
def Full {U O V : Type} (read : U → O) (valid : U → V → Prop) : Prop :=
  ∃ move : O → V, ∀ u, valid u (move (read u))

theorem criterion {U O V : Type} (read : U → O) (valid : U → V → Prop) :
    Full read valid ↔ ∀ o, ∃ v, ∀ u, read u = o → valid u v := by
  constructor
  · rintro ⟨move, good⟩ o
    exact ⟨move o, fun u eq => eq ▸ good u⟩
  · intro h
    exact ⟨fun o => (h o).choose, fun u => (h (read u)).choose_spec u rfl⟩

abbrev Old := Option State
def record : Old → Fox.Record
  | none => bare "fresh"
  | some s => ClockStudy.row s

def business (u : Old) : State := u.getD initial

theorem represented (u : Old) : represents ClockStudy.row (business u) (record u) := by
  cases u with
  | none => exact .inr ⟨rfl,rfl⟩
  | some _ => exact .inl rfl

/-- Version two keeps the old business state. -/
theorem reuse {p : Fox.Program} (fp : Faithful p) :
    Full (fun u => execute p (preset probe) (record u)) (fun u v => v = business u) := by
  refine ⟨fun o => (o.bind decode).getD initial, ?_⟩
  intro u
  dsimp only
  rw [follows fp _ _ _ (represented u), preset_trace]
  change (decode (logOf (business u) probe)).getD initial = business u
  rw [recover]
  rfl

/-- Version two also needs to know whether any commit occurred. -/
def notice (u : Old) (v : State × Bool) : Prop := v = (business u, u.isNone)

theorem lost {p : Fox.Program} (fp : Faithful p) {n : Nat} (t : Tree n) :
    ¬ Full (fun u => execute p t (record u)) notice := by
  rintro ⟨move, good⟩
  have fresh := good none
  have used := good (some initial)
  unfold notice at fresh used
  dsimp only at fresh used
  rw [follows fp t _ _ (represented none)] at fresh
  rw [follows fp t _ _ (represented (some initial))] at used
  have clash := congrArg Prod.snd (fresh.symm.trans used)
  contradiction

theorem restored {p : Fox.Program} (fp : Faithful p) :
    Full (fun u => (execute p (preset probe) (record u), (record u).tag == "fresh")) notice := by
  obtain ⟨move, good⟩ := reuse fp
  refine ⟨fun x => (move x.1, x.2), ?_⟩
  intro u
  have tag : ((record u).tag == "fresh") = u.isNone := by
    cases u with
    | none => rfl
    | some s =>
      cases s with
      | live p _ => cases p <;> rfl
      | _ => rfl
  exact Prod.ext (good u) tag

/-- All three conclusions apply to the same elaborated source program. -/
theorem result :
    Generated.inputLines.map (String.intercalate "\n") = [ClockStudy.sourceText] ∧
    Fox.Parser.DerivedFiles Generated.inputLines Generated.parsed ∧
    ∃ p, Fox.Source.exampleProgram Generated.parsed = .ok p ∧ Fox.Correct p ∧
      Full (fun u => execute p (preset probe) (record u)) (fun u v => v = business u) ∧
      (∀ n (t : Tree n), ¬ Full (fun u => execute p t (record u)) notice) ∧
      Full (fun u => (execute p (preset probe) (record u), (record u).tag == "fresh")) notice := by
  obtain ⟨src, parsed, p, compiled, correct, fp⟩ := ClockStudy.result
  exact ⟨src, parsed, p, compiled, correct, reuse fp, fun _ t => lost fp t, restored fp⟩

#print axioms result
#print axioms criterion
#print axioms reuse
#print axioms lost
#print axioms restored
end Migration
