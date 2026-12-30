import Fox.Portable.History
import Fox.Recorded

/- At a batch boundary no internal deliveries remain. The next input sees
   the whole population, including the ordered roles, clocks, concrete keys,
   undo frames and live receipt positions. Work is observable on this turn
   only. The caller saves it separately from the population. -/
namespace Fox.Portable.Linked
open Flow

-- Key values already contain the quoted ASCII spelling. Recover it from a
-- live field, even when the input that introduced it has long been dropped.
private def unpack (n : Nat) (tail : List Char) : List Char :=
  if n ≤ 1 then tail
  else unpack (n / 128) (Char.ofNat (n % 128) :: tail)
termination_by n
decreasing_by omega

private theorem unpack_fold (cs : List Char) (ascii : ∀ c ∈ cs, c.toNat < 128)
    (n : Nat) (pos : 0 < n) (tail : List Char) :
    unpack (cs.foldl (fun x c => 128*x + c.toNat) n) tail = unpack n (cs ++ tail) := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    have small := ascii c List.mem_cons_self
    simp only [List.foldl_cons,List.cons_append]
    rw [ih (fun a h => ascii a (by simp [h])) _ (by omega)]
    rw [unpack,ite_eq_right (by omega)]
    simp [Nat.mul_add_div (by decide : 0 < 128),Nat.div_eq_of_lt small,
      Nat.mod_eq_of_lt small]

def keyName (value : Int) : Option String :=
  let q := String.ofList (unpack value.toNat [])
  if keyValue q == value then some q else none

theorem keyName_of_ascii {s : String} (ascii : ∀ c ∈ s.toList, c.toNat < 128) :
    keyName (keyValue s) = some s := by
  have inv : String.ofList (unpack (keyValue s).toNat []) = s := by
    change String.ofList (unpack (s.toList.foldl (fun x c => 128*x + c.toNat) 1) []) = s
    rw [unpack_fold _ ascii _ (by decide),unpack]
    simp
  simp [keyName,inv]

private theorem ascii_char {c : Char} (h : c.isAlphanum || "_@.-".toList.contains c) :
    c.toNat < 128 := by
  have letters : "_@.-".toList = ['_', '@', '.', '-'] := rfl
  simp [letters,Char.isAlphanum,Char.isAlpha,Char.isDigit,Char.isUpper,Char.isLower,
    UInt32.le_iff_toNat_le] at h
  rcases h with ((upper | lower) | digit) | (rfl | rfl | rfl | rfl)
  · exact Nat.lt_of_le_of_lt upper.2 (by decide)
  · exact Nat.lt_of_le_of_lt lower.2 (by decide)
  · exact Nat.lt_of_le_of_lt digit.2 (by decide)
  all_goals decide

theorem keyName_quoted {field text q} (valid : Recorded.quotedKey field text = .ok q) :
    keyName (keyValue q) = some q := by
  simp only [Recorded.quotedKey,Bind.bind,Except.bind,Pure.pure,Except.pure] at valid
  split at valid <;> try contradiction
  rename_i h
  cases valid
  apply keyName_of_ascii
  simp [Bool.and_eq_true,List.all_eq_true] at h
  intro c hc
  have quote : "\"".toList = ['"'] := rfl
  simp [quote] at hc
  rcases hc with rfl | hc | rfl
  · decide
  · exact ascii_char (by simpa using h.2 c hc)
  · decide

structure Observation where
  committed : Bool
  records : Case
  finished : Bool
  requests : List Delivery
  pending : Option (Nat × String)

-- Recompute the lock after each batch, including a tie between two timers.
-- Pending case indices are zero-based until rendered for the caller.
def observe (m : Flow.Model) (p : Population) (x : Input) (result : Option Batch) :
    Check Observation := do
  let pop := next p result
  let some c := pop[x.index]? | throw "missing selected case"
  let mut pending := none
  if let some i := Host.lock m pop then
    let some who := firstDue m pop[i]! | throw "missing priority expiry"
    pending := some (i,who)
  return ⟨result.isSome,c,m.finished c,work result,pending⟩

-- Errors leave the caller's saved population in force. A blocked attempt
-- gives a normal reply but also keeps the entire population unchanged.
def attempt (m : Flow.Model) (p : Population) (x : Input) : Check Observation × Population :=
  match submit m p x with
  | .error msg => (.error msg,p)
  | .ok result =>
    match observe m p x result with
    | .error msg => (.error msg,p)
    | .ok reply => (.ok reply,next p result)

private theorem observes_commit {m p x result o} (ok : observe m p x result = .ok o) :
    o.committed = result.isSome := by
  simp only [observe,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
  repeat' first | split at ok | contradiction | cases ok
  all_goals rfl

-- A reference caller stores every committed input and nothing else.
noncomputable def replayStep (m : Flow.Model) (size : Nat) (history : List Input) (x : Input) :
    Check Observation × List Input :=
  match restore (accept m) (initial m size) history with
  | .error msg => (.error msg,history)
  | .ok p =>
    let reply := (attempt m p x).1
    match reply with
    | .ok o => (reply,if o.committed then history ++ [x] else history)
    | .error _ => (reply,history)

private theorem replay_step {m size history p} (prior : restore (accept m) (initial m size) history = .ok p)
    (x : Input) :
    let replayed := replayStep m size history x
    let resumed := attempt m p x
    replayed.1 = resumed.1 ∧ restore (accept m) (initial m size) replayed.2 = .ok resumed.2 := by
  simp only [replayStep,prior,attempt]
  cases h : submit m p x with
  | error => exact ⟨rfl,prior⟩
  | ok r =>
    simp only
    cases seen : observe m p x r with
    | error => exact ⟨rfl,prior⟩
    | ok o =>
      simp only [observes_commit seen]
      exact ⟨trivial,(resume prior h).1⟩

def turns {S : Type} (step : S → Input → Check Observation × S) :
    S → List Input → List (Check Observation) × S
  | s, [] => ([],s)
  | s, x :: xs =>
    let (a,t) := step s x
    let (answers,last) := turns step t xs
    (a :: answers,last)

/-- From any accepted prefix, keeping only the concrete population across
    every future turn is equivalent to replay from scratch. This includes
    blocked turns, errors, ordered work, completion and priority wakes. -/
theorem continuation {m size history p}
    (prior : restore (accept m) (initial m size) history = .ok p) (xs : List Input) :
    let replayed := turns (replayStep m size) history xs
    let resumed := turns (attempt m) p xs
    replayed.1 = resumed.1 ∧
      restore (accept m) (initial m size) replayed.2 = .ok resumed.2 := by
  induction xs generalizing history p with
  | nil => exact ⟨rfl,prior⟩
  | cons x xs ih =>
    have step := replay_step prior x
    have rest := ih step.2
    exact ⟨congr (congrArg List.cons step.1) rest.1,rest.2⟩

end Fox.Portable.Linked
