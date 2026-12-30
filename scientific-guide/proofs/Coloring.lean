import Interface

/- A request names the endpoints of an edge. An endpoint has a forced
   answer, and other vertices accept either answer. Every step is a loop. -/
namespace Coloring
open Branch Control Interface
variable {V E H S C : Type} (left right : E → V)

def proper (paint : V → C) := ∀ e, paint (left e) ≠ paint (right e)

def step : Step V (E × Bool) := fun x a y =>
  y = x ∧ (x = left a.1 → a.2 = false) ∧ (x = right a.1 → a.2 = true)

theorem total (simple : ∀ e, left e ≠ right e) (x : V) (e : E) :
    ∃ b, enabled (step left right) x (e, b) := by
  by_cases h : x = left e
  · exact ⟨false, x, rfl, fun _ => rfl, fun he => (simple e (h.symm.trans he)).elim⟩
  · exact ⟨true, x, rfl, fun he => (h he).elim, fun _ => rfl⟩

/-- Each endpoint pair must be separated by both the message and the
    first memory state, even with unlimited opportunity to write later. -/
theorem necessary {send : V → H} {c : Policy H S E Bool} {ro : E × Bool → Prop}
    (ok : Safe (step left right) (delivered Eq send) c ro) :
    proper left right send ∧ proper left right (c.enter ∘ send) := by
  have access (v : V) : Visits (step left right) (delivered Eq send) c v
      (c.enter (send v)) := .start ⟨v,rfl,rfl⟩
  have distinct : proper left right (c.enter ∘ send) := by
    intro e eq
    obtain ⟨_,_,a,_⟩ := (ok _ _ (access (left e)) e).1
    obtain ⟨_,_,_,b⟩ := (ok _ _ (access (right e)) e).1
    have ha : c.answer (c.enter (send (left e))) e = false := a rfl
    have hb : c.answer (c.enter (send (right e))) e = true := b rfl
    change c.enter (send (left e)) = c.enter (send (right e)) at eq
    rw [eq,hb] at ha
    contradiction
  exact ⟨fun e h => distinct e (congrArg c.enter h), distinct⟩

/-- A proper coloring supplies an encoder and a controller that never writes. -/
theorem realization (paint : V → C) (ok : proper left right paint)
    (ro : E × Bool → Prop) :
    ∃ c : Policy C C E Bool, Safe (step left right) (delivered Eq paint) c ro := by
  classical
  let c : Policy C C E Bool :=
    ⟨id, fun s e => if s = paint (left e) then false else true, fun s _ => s⟩
  refine ⟨c,?_⟩
  intro x s visit e
  have inv : s = paint x := by
    induction visit with
    | start h =>
      obtain ⟨v,rfl,rfl⟩ := h
      rfl
    | step _ move ih =>
      rw [move.1]
      exact ih
  refine ⟨⟨x,rfl,?_,?_⟩,fun _ => rfl⟩
  · intro hx
    change x = left e at hx
    simp [c,inv,hx]
  · intro hx
    change x = right e at hx
    simp [c,inv,hx,(ok e).symm]

theorem reduction (C : Type) (ro : E × Bool → Prop) :
    (∃ (send : V → C) (c : Policy C C E Bool),
      Safe (step left right) (delivered Eq send) c ro) ↔
    ∃ paint : V → C, proper left right paint := by
  constructor
  · rintro ⟨send,c,ok⟩
    exact ⟨send,(necessary left right ok).1⟩
  · rintro ⟨paint,ok⟩
    exact ⟨paint,realization left right paint ok ro⟩

#print axioms total
#print axioms reduction
end Coloring
