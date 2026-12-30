import FlatReplay

/- A small checker for *variable-free* primitive proof obligations.
   Refuses an open formula, even when it happens to be valid. This is a
   second check in addition to the complete behavioral comparison. -/
namespace FlatCertificate
open Fox ClockModel FlatReplay

def closed : Expr → Bool
  | .var _ => false
  | .op _ x y => closed x && closed y
  | .choose p x y => closed p && closed x && closed y
  | _ => true

theorem independent (e : Expr) (h : closed e) (env : Assignment) :
    e.val env = e.val [] := by
  induction e with
  | var => contradiction
  | truth | num => rfl
  | op _ a b ia ib =>
    simp only [closed,Bool.and_eq_true] at h
    simp only [Expr.val,ia h.1,ib h.2]
  | choose p a b ip ia ib =>
    simp only [closed,Bool.and_eq_true] at h
    simp only [Expr.val,ip h.1.1,ia h.1.2,ib h.2]

def test (q : Query) := closed q.formula &&
    decide ((q.formula.val [] = 1) ↔ q.witness = true)

theorem correct (q : Query) (h : test q) : q.Valid := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Query.Valid
  split
  next y => exact ⟨[],h.2.mpr y⟩
  next n =>
    intro ρ sat
    apply n
    apply h.2.mp
    rw [← independent _ h.1 ρ]
    exact sat

def allChecks (src : String) : Bool :=
  check src && (match Parser.parse src with
  | .error _ => false
  | .ok tree =>
    match Source.exampleProgram [tree] with
    | .error _ => false
    | .ok p => (generateVCs p).all test)

def Certified (src : String) :=
  ∃ t p, Parser.parse src = .ok t ∧ Parser.DerivedFiles [src.splitOn "\n"] [t] ∧
    Source.exampleProgram [t] = .ok p ∧ Correct p ∧
    ∀ s x, represents flat s x → ∀ es : List Request,
      run p x (es.map port) = .ok (expected flat s es)

theorem sound (src : String) (verified : allChecks src = true) : Certified src := by
  rw [allChecks,Bool.and_eq_true] at verified
  obtain ⟨steps,obligations⟩ := verified
  obtain ⟨t,p,parsed,derived,compiled,words⟩ := FlatReplay.sound _ steps
  refine ⟨t,p,parsed,derived,compiled,verification_sound _ ?_,words⟩
  simp only [parsed,compiled] at obligations
  intro q h
  exact correct q (List.all_eq_true.mp obligations q h)

#print axioms independent
#print axioms sound
end FlatCertificate
