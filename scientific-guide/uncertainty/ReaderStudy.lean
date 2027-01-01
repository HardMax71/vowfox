import Fox.Decision.Denotation
import Fox.Decision.Scalar
import Fox.Decision.Traversal

/- Successful reads preserve different observations. The raw expression
   need not have come from the surface language. -/
namespace ReaderStudy
open Fox Fox.Core

theorem read_term {e : Expr} {t : Term} (h : Term.read e = .ok t) :
    t.compile = e := by
  fun_induction Term.read e generalizing t
  all_goals
    repeat obtain ⟨_, _, h⟩ := Check.bind_ok h
    cases h
    all_goals simp_all [Term.compile]

theorem read_guard {e : Expr} {g : Guard} (h : Guard.read e = .ok g) (ρ : Assignment) :
    e.Holds ρ ↔ g.denote ρ := by
  fun_induction Guard.read e generalizing g
  all_goals
    repeat obtain ⟨_, _, h⟩ := Check.bind_ok h
    cases h
    all_goals try solve | simp_all [Guard.denote]
  all_goals
    rename_i a ha b hb _
    rw [← Guard.correct, Guard.compile, read_term ha, read_term hb]

private theorem read_fields {xs : Table Expr} {ys : Table Term}
    (h : xs.mapM (fun (k,v) => do return (k,← Term.read v)) = .ok ys) :
    ys.map (fun (k,v) => (k,v.compile)) = xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons p xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, head, h⟩ := Check.bind_ok h
    obtain ⟨_, tail, h⟩ := Check.bind_ok h
    obtain ⟨_, val, head⟩ := Check.bind_ok head
    cases head
    cases h
    simp [read_term val, ih tail]

theorem read_template {r : Record} {t : Template} (h : Template.read r = .ok t) :
    t.compile = r := by
  obtain ⟨_, fields, h⟩ := Check.bind_ok h
  cases h
  simp [Template.compile,read_fields fields]

-- The reader discards the second argument of unary negation. Recompiling
-- supplies the canonical argument, so structural equality would fail.
private def unusedOperand := Expr.op .neg .yes .no
#guard (Guard.read unusedOperand).toOption == some (.neg (.truth true))
#guard Guard.compile (.neg (.truth true)) != unusedOperand

-- Reader success alone cannot establish the previous phase's typing.
private def rawTest := Expr.choose (.num 2) (.num 3) (.num 4)
#guard (Term.read rawTest).toOption == some (.select (.num 2) (.literal 3) (.literal 4))
#guard rawTest.val [] == 4
#guard rawTest.smt == "(ite 2 3 4)"

-- The earlier phase rejects the same numeric test. Change only the test
-- to a predicate to see the expression accepted.
private def conditional (test : Node) :=
  expression {} [] (Scalar.choose test (Scalar.num 1 3) (Scalar.num 1 4))
#guard (conditional (Scalar.num 1 2)).toOption.isNone
#guard (conditional (Scalar.atom 1 "true")).toOption ==
  some (.choose .yes (.num 3) (.num 4), "")

-- The compiled representation permits more terms than the reader accepts.
#guard (Term.read (.op (.round .up) (.num 3) (.num 0))).toOption.isNone
#guard (Term.round .up (.literal 3) 0).compile == .op (.round .up) (.num 3) (.num 0)

#print axioms read_term
#print axioms read_guard
#print axioms read_template
end ReaderStudy
