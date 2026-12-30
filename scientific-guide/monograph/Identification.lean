import ClockModel

/- The observer sees the disposition and the list of requested work.
   Its test runs on a private copy and never reads the successor record. -/
namespace Identification
open ClockModel Fox Phase Request State

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
deriving instance DecidableEq for Phase, State

abbrev Obs := Except String (List Record)
def dummy (_ : State) := bare ""
def output (s : State) (e : Request) : Obs := visible (answer dummy s e)
def logOf (s : State) (w : List Request) := (expected dummy s w).map visible

def probe : List Request := [feeReply, info, infoReply] ++ List.replicate 19 day

def token : Obs → String
  | .error _ => "-"
  | .ok [w] => w.tag
  | .ok _ => ""

def decode (xs : List Obs) : Option State :=
  let names := xs.map token
  let ticks := ((names.drop 3).takeWhile (· == "Work.Tick")).length
  if lt : ticks < 20 then
    let atPhase (p : Phase) := some (live p ⟨ticks, lt⟩)
    match names.take 3 with
    | ["-", "Work.Accepted", "Work.Accepted"] => atPhase A
    | ["-", "-", "-"] => atPhase B
    | ["-", "-", "Work.Accepted"] => atPhase I
    | ["Work.Accepted", "Work.Accepted", "Work.Accepted"] => atPhase F
    | ["Work.Accepted", "-", "-"] => atPhase G
    | ["Work.Met", _, _] => some met
    | ["Work.Miss", _, _] => some miss
    | _ => none
  else none

theorem recover (s : State) : decode (logOf s probe) = some s := by
  cases s with
  | live p n => revert n; cases p <;> decide +kernel
  | _ => decide +kernel

theorem distinguish (s t : State) : logOf s probe = logOf t probe ↔ s = t := by
  constructor
  · intro h
    exact Option.some.inj ((recover s).symm.trans ((congrArg decode h).trans (recover t)))
  · intro h; rw [h]

/- A tree of depth n chooses its next request after each observed reply.
   An algorithm stopping early can pad the rest with arbitrary requests. -/
inductive Tree : Nat → Type
  | stop : Tree 0
  | ask {n : Nat} (e : Request) (next : Obs → Tree n) : Tree (n+1)

def trace : {n : Nat} → Tree n → State → List Obs
  | _, .stop, _ => []
  | _, .ask e k, s =>
    output s e :: trace (k (output s e)) (nextState s e)

def preset : (w : List Request) → Tree w.length
  | [] => .stop
  | e :: w => .ask e (fun _ => preset w)

theorem preset_trace (w : List Request) (s : State) :
    trace (preset w) s = logOf s w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    simp only [preset,trace,ih,logOf,expected,List.map_cons,output]

theorem sufficient (s : State) : decode (trace (preset probe) s) = some s := by
  rw [preset_trace,recover]

private theorem tick {n : Nat} (k : Obs → Tree n) (p : Phase)
    (a b : Fin 20) (ha : n + 1 ≤ a.val) (hb : n + 1 ≤ b.val)
    (ih : ∀ (t : Tree n) (q : Phase) (i j : Fin 20), n ≤ i.val → n ≤ j.val →
      trace t (live q i) = trace t (live q j)) :
    trace (.ask day k) (live p a) = trace (.ask day k) (live p b) := by
  have na : a.val ≠ 0 := by omega
  have nb : b.val ≠ 0 := by omega
  cases p <;> simp [trace,output,nextState,answer,step,counting,visible,na,nb,dummy] <;>
    exact ih _ _ _ _ (by first | omega | change n ≤ _ - 1; omega) (by first | omega | change n ≤ _ - 1; omega)

/-- In fewer than r requests, no test can tell two cases in the same
    phase apart if both have at least r days left. The index is days minus one. -/
theorem hidden {n : Nat} (t : Tree n) (p : Phase) (a b : Fin 20)
    (ha : n ≤ a.val) (hb : n ≤ b.val) :
    trace t (live p a) = trace t (live p b) := by
  induction n generalizing p a b with
  | zero => cases t; rfl
  | succ n ih =>
    cases t with
    | ask e k =>
      cases e with
      | day => exact tick k p a b ha hb ih
      | determine => cases p <;> first | rfl | exact congrArg (List.cons _) (ih _ _ a b (by omega) (by omega))
      | _ =>
        cases p <;> simp [trace,output,nextState,answer,step,toll,visible,dummy] <;>
          exact ih _ _ a b (by omega) (by omega)

theorem waiting {n : Nat} (t : Tree n) (h : n ≤ 19) :
    trace t (live I 18) = trace t (live I 19) := by
  cases t with
  | stop => rfl
  | @ask m e k =>
    have a : m ≤ (18 : Fin 20).val := by change m ≤ (18 : Nat); omega
    have b : m ≤ (19 : Fin 20).val := by change m ≤ (19 : Nat); omega
    cases e <;> simp [trace,output,nextState,answer,step,toll,visible,counting,dummy] <;>
      exact hidden _ _ _ _ a b

def Ambiguous {n : Nat} (t : Tree n) (p q : Phase) : Prop :=
  trace t (live p 0) = trace t (live q 0) ∨
  trace t (live p 18) = trace t (live p 19)

private def yes : Obs := .ok [bare "Work.Accepted"]
private def no : Obs := .error "Unavailable"
private def paused : Obs := .ok [bare "Work.Paused"]

private theorem prefixed {n : Nat} {t : Tree n} {p q : Phase}
    (o : Obs) (h : Ambiguous t p q) :
    (o :: trace t (live p 0) = o :: trace t (live q 0)) ∨
    (o :: trace t (live p 18) = o :: trace t (live p 19)) :=
  h.imp (congrArg (List.cons o)) (congrArg (List.cons o))

/-- The two pairs must be separated along a common branch until the
    first information request that actually changes A to I. -/
theorem barrier {n : Nat} (t : Tree n) :
    (n ≤ 20 → Ambiguous t A B) ∧ (n ≤ 21 → Ambiguous t F G) := by
  induction t with
  | stop => exact ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  | @ask n e k ih =>
    constructor
    · intro h
      cases e with
      | day | determine => exact .inl rfl
      | info => exact .inr (congrArg (List.cons yes) (waiting (k yes) (by omega)))
      | fee => exact prefixed yes ((ih yes).2 (by omega))
      | feeReply | infoReply => exact prefixed no ((ih no).1 (by omega))
    · intro h
      cases e with
      | feeReply => exact prefixed yes ((ih yes).1 (by omega))
      | day => exact prefixed paused ((ih paused).2 (by omega))
      | _ => exact prefixed no ((ih no).2 (by omega))

theorem lower {n : Nat} (t : Tree n) (inj : Function.Injective (trace t)) :
    22 ≤ n := by
  apply Nat.le_of_not_gt
  intro h
  rcases (barrier t).2 (by omega) with bad | bad
  · exact (by decide : live F 0 ≠ live G 0) (inj bad)
  · exact (by decide : live F 18 ≠ live F 19) (inj bad)

theorem handoff {M : Type} (send : State → M) (simulate : M → List Obs)
    (faithful : ∀ s, simulate (send s) = logOf s probe) : Function.Injective send := by
  intro s t same
  apply (distinguish s t).mp
  rw [←faithful, ←faithful, same]

#print axioms sufficient
#print axioms waiting
#print axioms lower
#print axioms handoff
end Identification
