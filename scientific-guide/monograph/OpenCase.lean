import Identification

namespace Identification
open ClockModel Phase State Request

def finish : {n : Nat} → Tree n → State → State
  | _, .stop, s => s
  | _, .ask e k, s => finish (k (output s e)) (nextState s e)

def stillOpen : State → Prop
  | .live _ _ => True
  | _ => False

private theorem terminal {n : Nat} (t : Tree n) :
    finish t met = met ∧ finish t miss = miss := by
  induction t with
  | stop => exact ⟨rfl,rfl⟩
  | ask e k ih =>
    exact ⟨(ih (output met e)).1, (ih (output miss e)).2⟩

/-- If the shorter case avoids expiry, every longer allowance in the
    same phase produces the same log. A timely close merges the two. -/
theorem unresolved {n : Nat} (t : Tree n) (p : Phase) (a b : Fin 20)
    (lt : a.val < b.val) (saved : finish t (live p a) ≠ miss) :
    trace t (live p a) = trace t (live p b) := by
  induction t generalizing p a b with
  | stop => rfl
  | ask e k ih =>
    cases e with
    | day =>
      cases p with
      | A | B =>
        by_cases exhausted : a.val = 0
        · simp [finish, nextState, step, counting, exhausted] at saved
          exact False.elim (saved (terminal _).2)
        · have hb : b.val ≠ 0 := by omega
          simp [trace, finish, output, nextState, answer, step, counting, visible,
            exhausted, hb, dummy] at saved ⊢
          exact ih _ _ _ _ (by change a.val - 1 < b.val - 1; omega) saved
      | I | F | G => exact congrArg (List.cons _) (ih _ _ _ _ lt saved)
    | determine =>
      cases p with
      | A | B => rfl
      | I | F | G => exact congrArg (List.cons _) (ih _ _ _ _ lt saved)
    | _ =>
      cases p <;> exact congrArg (List.cons _) (ih _ _ _ _ lt saved)

theorem mustExpire {n : Nat} (t : Tree n) (inj : Function.Injective (trace t))
    (p : Phase) (a : Fin 20) (short : a.val < 19) :
    finish t (live p a) = miss := by
  apply Classical.byContradiction
  intro saved
  have eq := inj (unresolved t p a 19 short saved)
  have impossible : a.val = 19 := congrArg Fin.val (State.live.inj eq).2
  omega

theorem mustClose {n : Nat} (t : Tree n) (inj : Function.Injective (trace t)) (p : Phase) :
    ¬ stillOpen (finish t (live p 0)) := by
  rw [mustExpire t inj p 0 (by decide)]
  exact id

theorem fullAllowance (p : Phase) :
    finish (preset probe) (live p 19) = live B 0 := by
  cases p <;> decide +kernel

#print axioms unresolved
#print axioms mustExpire
#print axioms fullAllowance
#print axioms mustClose
end Identification
