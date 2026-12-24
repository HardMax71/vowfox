import Fox.Semantics

/- One mailbox turn. The host supplies elapsed milliseconds since entering
   the current stage. A wake has no external message. A late message follows
   the expiry in this same atomic turn, even if the message is then refused. -/
namespace Fox.Timed
variable {S E W : Type}

def due (delay : S → Option Nat) (s : S) (age : Nat) :=
  (delay s).any (age > ·)

def run (delay : S → Option Nat) (valid : S → Bool) (internal : E → Bool) (expiry : E)
    (step : S → E → Option (Result S W)) (s : S) (age : Nat) (e : Option E) :
    Option (List (Result S W)) := do
  guard (valid s && !e.any internal)
  let first ← if due delay s age then do
      let d ← step s expiry
      pure [d]
    else pure []
  let current := first.foldl Result.after s
  match e with
  | none => return first
  | some input => return first ++ [← step current input]

def Turn (delay : S → Option Nat) (valid : S → Prop) (internal : E → Bool) (expiry : E)
    (step : S → E → Result S W → Prop) (s : S) (age : Nat) (e : Option E)
    (out : List (Result S W)) : Prop :=
  valid s ∧ e.any internal = false ∧
  ∃ first : List (Result S W),
    (if ∃ d, delay s = some d ∧ d < age then
        ∃ a, step s expiry a ∧ first = [a]
     else first = []) ∧
    match e with
    | none => out = first
    | some input => ∃ a, step (first.foldl Result.after s) input a ∧ out = first ++ [a]

theorem correct {delay : S → Option Nat} {valid : S → Bool} {internal : E → Bool}
    {expiry : E} {step : S → E → Option (Result S W)}
    {relation : S → E → Result S W → Prop}
    (exactStep : ∀ s e d, step s e = some d ↔ relation s e d)
    (s : S) (age : Nat) (e : Option E) (out : List (Result S W)) :
    run delay valid internal expiry step s age e = some out ↔
      Turn delay (fun t => valid t) internal expiry relation s age e out := by
  have first : due delay s age = true ↔ ∃ d, delay s = some d ∧ d < age := by
    cases h : delay s <;> simp [due,h]
  unfold run Turn
  simp only [← exactStep,← first]
  cases e <;> by_cases ok : valid s = true <;>
    by_cases late : due delay s age = true <;>
    simp [ok,late,guard,Option.bind_eq_some_iff] <;> grind
end Fox.Timed
