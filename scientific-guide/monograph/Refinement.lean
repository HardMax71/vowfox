import Std

/- The relation 'start' pairs each permitted business entry with the
   actual record supplied at that entry. All requests in this interface
   are local and observable. A refusal is an ordinary prescribed reply. -/
namespace Refinement
variable {X Q E O : Type}

inductive Path (step : X → E → O → X → Prop) : X → List (E × O) → Prop
  | nil (x : X) : Path step x []
  | cons {x x' : X} {e : E} {o : O} {w : List (E × O)} :
      step x e o x' → Path step x' w → Path step x ((e, o) :: w)

variable (step : X → E → O → X → Prop)
variable (run : Q → E → Option (O × Q)) (start : X → Q → Prop)

def matchesLog (q : Q) : List (E × O) → Prop
  | [] => True
  | (e, o) :: w => ∃ q', run q e = some (o, q') ∧ matchesLog q' w

def Exact : Prop :=
  ∀ x q, start x q → ∀ w, Path step x w → matchesLog run q w

def Preserved (R : X → Q → Prop) : Prop :=
  ∀ x q, R x q → ∀ e o x', step x e o x' →
    ∃ q', run q e = some (o, q') ∧ R x' q'

/-- The maximal relation uses all prescribed futures of each business state.
    Determinism is needed to pick a single successor for all continuations. -/
theorem criterion :
    Exact step run start ↔
      ∃ R, (∀ x q, start x q → R x q) ∧ Preserved step run R := by
  constructor
  · intro h
    refine ⟨fun x q => ∀ w, Path step x w → matchesLog run q w, h, ?_⟩
    intro x q good e o y edge
    obtain ⟨q', eq, _⟩ := good _ (.cons edge (.nil y))
    refine ⟨q', eq, ?_⟩
    intro w path
    obtain ⟨q'', eq', rest⟩ := good _ (.cons edge path)
    have same : q' = q'' := (Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))).2
    exact same.symm ▸ rest
  · rintro ⟨R, base, keep⟩ x q entry w path
    have link := base x q entry
    clear entry
    induction path generalizing q with
    | nil => exact True.intro
    | cons edge _ ih =>
      obtain ⟨q', eq, link'⟩ := keep _ _ link _ _ _ edge
      exact ⟨q', eq, ih _ link'⟩

#print axioms criterion
end Refinement
