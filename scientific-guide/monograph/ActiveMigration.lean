import Std

/- A migration experiment acts on one copy of an old record. The original
   case u determines which targets are allowed, even after the copy changes.
   The experiment sees only the reply to its current request. -/
namespace ActiveMigration

abbrev Belief (U Q : Type) := U → Q → Prop

inductive Tree (E O V : Type) where
  | stop (v : V)
  | ask (e : E) (next : O → Tree E O V)

variable {U Q E O V : Type}

/-- Requests may stop early. Every branch, even an impossible one, has
    at most the given number of requests. -/
def Bounded : Nat → Tree E O V → Prop
  | _, .stop _ => True
  | 0, .ask _ _ => False
  | d + 1, .ask _ next => ∀ o, Bounded d (next o)

theorem Bounded.more {d : Nat} {t : Tree E O V} (h : Bounded d t) :
    Bounded (d+1) t := by
  induction d generalizing t with
  | zero =>
    cases t with
    | stop => trivial
    | ask => exact False.elim h
  | succ d ih =>
    cases t with
    | stop => trivial
    | ask e k => exact fun o => ih (h o)

variable (step : Q → E → O × Q) (K : U → V → Prop)

/-- The tree cannot inspect the evolving record q. Its branch is indexed
    by the observable reply, and only the simulator carries q forward. -/
def run : Tree E O V → Q → V
  | .stop v, _ => v
  | .ask e next, q =>
    let (o, q') := step q e
    run (next o) q'

def Solves (B : Belief U Q) (t : Tree E O V) : Prop :=
  ∀ u q, B u q → K u (run step t q)

def Possible (B : Belief U Q) : Prop := ∃ u q, B u q

def after (B : Belief U Q) (e : E) (o : O) : Belief U Q :=
  fun u q' => ∃ q, B u q ∧ step q e = (o, q')

/-- At depth zero a common target must exist. One additional request
    is useful if each possible reply leaves a solvable residual problem. -/
def Win : Nat → Belief U Q → Prop
  | 0, B => ∃ v, ∀ u q, B u q → K u v
  | d + 1, B => Win d B ∨
      ∃ e, ∀ o, Possible (after step B e o) → Win d (after step B e o)

theorem split (B : Belief U Q) (e : E) (k : O → Tree E O V) :
    Solves step K B (.ask e k) ↔
      ∀ o, Solves step K (after step B e o) (k o) := by
  constructor
  · intro h o u q' hq'
    obtain ⟨q, hq, eq⟩ := hq'
    have h' := h u q hq
    rw [run, eq] at h'
    exact h'
  · intro h u q hq
    cases eq : step q e with
    | mk o q' =>
      rw [run, eq]
      exact h o u q' ⟨q, hq, eq⟩

/-- A nonempty initial belief supplies at least one possible reply to
    every request. This lets us fill unreachable branches without requiring
    an arbitrary default element of the target type. -/
theorem criterion (d : Nat) (B : Belief U Q) (present : Possible B) :
    Win step K d B ↔
      ∃ t : Tree E O V, Bounded d t ∧ Solves step K B t := by
  induction d generalizing B with
  | zero =>
    constructor
    · rintro ⟨v, h⟩
      exact ⟨.stop v, trivial, h⟩
    · rintro ⟨t, ht, h⟩
      cases t with
      | stop v => exact ⟨v, h⟩
      | ask => exact False.elim ht
  | succ d ih =>
    rw [Win]
    constructor
    · rintro (done | ⟨e, next⟩)
      · obtain ⟨t, ht, h⟩ := (ih B present).mp done
        exact ⟨t, ht.more, h⟩
      · have branches (o : O) (ho : Possible (after step B e o)) :=
          (ih _ ho).mp (next o ho)
        obtain ⟨u, q, hq⟩ := present
        obtain ⟨fallback, hb, _⟩ :=
          branches (step q e).1 ⟨u, (step q e).2, q, hq, rfl⟩
        have fill (o : O) : ∃ t, Bounded d t ∧ Solves step K (after step B e o) t := by
          by_cases h : Possible (after step B e o)
          · exact branches o h
          · exact ⟨fallback, hb, fun u' y hy => False.elim (h ⟨u', y, hy⟩)⟩
        let k := fun o => (fill o).choose
        exact ⟨.ask e k, fun o => (fill o).choose_spec.1,
          (split step K B e k).mpr (fun o => (fill o).choose_spec.2)⟩
    · rintro ⟨t, ht, h⟩
      cases t with
      | stop v => exact .inl ((ih B present).mpr ⟨.stop v, by simp [Bounded], h⟩)
      | ask e k =>
        exact .inr ⟨e, fun o ho =>
          (ih _ ho).mpr ⟨k o, ht o, (split step K B e k).mp h o⟩⟩

#print axioms criterion
end ActiveMigration
