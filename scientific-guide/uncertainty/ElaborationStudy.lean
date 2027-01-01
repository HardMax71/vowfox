import Fox.Decision.Contracts
import Fox.Decision.Scalar
import Fox.Decision.Elaboration

namespace ElaborationStudy
open Fox Fox.Core Fox.Nominal

variable {m : SchemaSet} {Γ Δ : Fields} {σ : Values} {k : Kind} {e : Expr}

-- When replacements come from a typed environment, compare the source
-- names before erasing them. Re-checking the bare number loses its origin.
def Accepts (m : SchemaSet) (Γ Δ : Fields) (env : Env) : Prop :=
  ∀ x t, Γ.lookup x = some t →
    match env.lookup x with
    | none => Δ.lookup x = some t
    | some (e,s) => compatible m s t ∧ Form m Δ (.data s) e

def erase (env : Env) : Values := env.map fun (name,v) => (name,v.1)

theorem Accepts.fits {env : Env} (h : Accepts m Γ Δ env) : Fits m Γ Δ (erase env) := by
  intro x t ht
  specialize h x t ht
  unfold erase
  rw [Table.lookup_map env x Prod.fst]
  cases he : env.lookup x with
  | none => rw [he] at h; exact .field h
  | some v =>
    obtain ⟨e,s⟩ := v
    rw [he] at h
    exact .specialise h.1 h.2

-- The existing evaluator theorem deals with values. The extra premise
-- lets us also re-read the resulting tree with both printers unchanged.
theorem afterSubst (h : Form m Γ k e) (hs : Fits m Γ Δ σ) (ρ : Assignment) :
    Readable k (e.subst σ) ∧ (e.subst σ).val ρ =
      e.val (σ.map (fun x => (x.1, x.2.val ρ)) ++ ρ) :=
  ⟨(h.subst hs).readable, subst_preserves_semantics e ρ σ⟩

private def counts : SchemaSet := { types := [("Count", .number 0 100)] }
private def fields : Fields := [("n","Count"), ("k","Count")]
private def amount : Expr :=
  .choose (.op (.cmp .eq) (.var "state_k") (.var "state_n"))
    (.op (.round .down) (.op .mul (.var "state_n") (.num 2)) (.num 3))
    (.op .sub (.var "state_n") (.var "state_k"))

-- Start at the same flattened syntax nodes as the scalar expander.
open Scalar in
private def source :=
  let n := Node.mk "atom" 7 #[token 7 "state",token 7 ".",token 7 "n"]
  let k := Node.mk "atom" 7 #[token 7 "state",token 7 ".",token 7 "k"]
  choose (binary k "==" n)
    (rounded "round_down" (binary n "*" (token 7 "2")) 3) (binary n "-" k)

private def renameN : Values := [("state_n",.var "z"),("state_n",.truth true)]
private def target : Fields := [("z","Count"), ("state_k","Count")]

private theorem renames : Fits counts (fields.resolved "state") target renameN := by
  intro x t h
  simp [Fields.resolved,fields, List.lookup_cons] at h
  split at h
  · simp_all [beq_iff_eq]
    subst t
    exact .field rfl
  · split at h
    · simp_all [beq_iff_eq]
      subst t
      exact .field rfl
    · contradiction

theorem billing :
    expression counts (scope "state" fields) source = .ok (amount,"Count") ∧
    Form counts target (.data "Count") (amount.subst renameN) := by
  have result : (expression counts (scope "state" fields) source).toOption =
      some (amount,"Count") := by decide +kernel
  cases ok : expression counts (scope "state" fields) source <;> simp [ok,Except.toOption] at result
  subst_vars
  have inputs := typed_scope counts "state" fields (by simp [fields])
  exact ⟨rfl,(expression_typed rfl inputs ok).subst renames⟩

#guard (amount.subst renameN).val [("z",7),("state_k",7)] == 4
#guard (amount.subst renameN).val [("z",7),("state_k",1)] == 6

-- A bad first entry also reaches the test under the conditional.
private def bad : Values := [("state_n",.truth true),("state_n",.var "z")]

example : ¬Fits counts (fields.resolved "state") target bad := by
  intro h
  obtain ⟨t, ht, _⟩ := (h "state_n" "Count" rfl).readable
  change Term.read (.truth true) = .ok t at ht
  cases ht

#guard (amount.subst bad).smt == "(ite (= state_k true) (round_down (* true 2) 3) (- true state_k))"

private def sameRange : SchemaSet :=
  { types := [("Cost",.number 0 100),("Count",.number 0 100)] }
private def wrongName : Env := [("n",.num 7,"Cost")]

example : ¬Accepts sameRange [("n","Count")] [] wrongName := by
  intro h
  have bad : compatible sameRange "Cost" "Count" := (h "n" "Count" rfl).1
  cases bad

-- Without the name, seven can be taken for a fresh literal of type Count.
example : Fits sameRange [("n","Count")] [] (erase wrongName) := by
  intro x t h
  simp [List.lookup_cons] at h
  split at h
  · simp_all [beq_iff_eq]
    subst t
    exact .specialise (s := "") rfl (.num 7)
  · contradiction

#print axioms Accepts.fits
#print axioms Form.subst
#print axioms Form.readable
#print axioms afterSubst
#print axioms billing
end ElaborationStudy
