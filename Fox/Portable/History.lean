import Fox.Extension.Journal
import Fox.Flow.Host

/- The store belongs to the caller. Reconstruct only from committed inputs.
   A replayed prefix cannot contribute any work to the new reply. -/
namespace Fox.Portable

/-- History is oldest first. Each step must have committed. -/
def restore {State Input : Type} (apply : State → Input → Check State) (initial : State) :
    List Input → Check State
  | [] => .ok initial
  | x :: xs => match apply initial x with
    | .error msg => .error msg
    | .ok next => restore apply next xs

theorem restore_preserves {S I : Type} {apply : S → I → Check S} {P : S → Prop}
    (step : ∀ s i t, P s → apply s i = .ok t → P t)
    {s : S} {inputs : List I} {t : S} (first : P s) (ok : restore apply s inputs = .ok t) : P t := by
  induction inputs generalizing s with
  | nil => simp [restore] at ok; exact ok ▸ first
  | cons i xs ih =>
    cases h : apply s i with
    | error => simp [restore,h] at ok
    | ok u => exact ih (step s i u first h) (by simpa [restore,h] using ok)

-- Saving the new typed input and reconstructing on the following call
-- gives exactly the accepted state. No work is part of the stored prefix.
theorem restore_append {S I : Type} {apply : S → I → Check S} {xs : List I} {s t : S}
    (prior : restore apply s xs = .ok t) (x : I) :
    restore apply s (xs ++ [x]) = apply t x := by
  induction xs generalizing s with
  | nil =>
    simp [restore] at prior
    subst t
    cases h : apply s x <;> simp [restore,h]
  | cons i xs ih =>
    cases h : apply s i with
    | error => simp [restore,h] at prior
    | ok u =>
      simp only [restore,h,List.cons_append] at prior ⊢
      exact ih prior

namespace Receipts
open Journal

structure Post where
  id : String
  revision : Nat
  command : Command

def submit (m : Program) (j : Spec) (b : Book) (x : Post) :=
  submitChecked m j b x.id x.revision x.command

def accept (m : Program) (j : Spec) (b : Book) (x : Post) : Check Book :=
  match submit m j b x with
  | .error msg => .error msg
  | .ok (.reject reason,_) => .error s!"rejected journal entry {x.id} in history: {reason}"
  | .ok (.commit ..,t) => .ok t

theorem consistent {m j xs b} (ok : restore (accept m j) {} xs = .ok b) :
    Consistent m j b := by
  refine restore_preserves (P := Consistent m j) (s := {}) ?_ ⟨.nil,rfl,by simp,by simp⟩ ok
  intro s x t prior step
  unfold accept at step
  split at step <;> try contradiction
  rename_i h
  cases step
  exact (checked_sound prior h).1

theorem resume {m j xs b x state work t}
    (history : restore (accept m j) {} xs = .ok b)
    (step : submit m j b x = .ok (.commit state work,t)) :
    restore (accept m j) {} (xs ++ [x]) = .ok t := by
  rw [restore_append history, accept, step]

theorem refused {m j xs b x reason t}
    (history : restore (accept m j) {} xs = .ok b)
    (step : submit m j b x = .ok (.reject reason,t)) : t = b :=
  (submit_sound (consistent history) (checked_sound (consistent history) step).2).2

end Receipts

namespace Linked
open Flow

structure Input where
  index : Nat
  delay : Nat
  event : Delivery

-- Use a representative only to authorise the scheduling decision. Keep
-- concrete identities and the full elapsed time in the actual batch.
def representative (m : Flow.Model) (p : Population) (x : Input) : Host.Attempt :=
  let c := p[x.index]!
  let e := x.event
  let ep := (e.1,e.2.tag)
  let candidate := if m.accepts.contains ep then
    let schema := Host.schema m ep
    let values := e.2.fields.map (fun (_,v) => v.val [])
    Host.message m ep (Payload.canonical (fixedKeys m) (liveKeys c) schema values)
  else e
  ⟨x.index,Host.atDelay m c x.delay,candidate⟩

def submit (m : Flow.Model) (p : Population) (x : Input) : Check (Option Batch) :=
  if x.index ≥ p.size then .error "case outside the population"
  else if (Host.lock m p).isSome && x.delay != 0 then .error "a pending expiry must run at zero delay"
  else if Host.permits m p (Host.lock m p) (representative m p x) then
    batch m p x.index (Host.advance m p[x.index]! x.delay) x.event
  else .error s!"input {x.event.1}.{x.event.2.tag} is not permitted, check timer priority and declared inputs"

theorem admitted {m p x b} (ok : submit m p x = .ok b) :
    x.index < p.size ∧ ((Host.lock m p).isSome → x.delay = 0) ∧
    Host.Permitted m p (representative m p x) ∧
    batch m p x.index (Host.advance m p[x.index]! x.delay) x.event = .ok b := by
  unfold submit at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i range delay permit
  exact ⟨Nat.lt_of_not_ge range, by simpa using delay,Host.permits_iff.mp permit,ok⟩

def accept (m : Flow.Model) (p : Population) (x : Input) : Check Population :=
  match submit m p x with
  | .error msg => .error msg
  | .ok none => .error "blocked flow input in history"
  | .ok (some b) => .ok b.population

def next (p : Population) (result : Option Batch) := (result.map Batch.population).getD p
def work (result : Option Batch) := (result.map Batch.work).getD []

theorem resume {m size xs p x result}
    (history : restore (accept m) (initial m size) xs = .ok p)
    (step : submit m p x = .ok result) :
    restore (accept m) (initial m size) (if result.isSome then xs ++ [x] else xs) =
      .ok (next p result) ∧ (result = none → next p result = p ∧ work result = []) := by
  cases result with
  | none => exact ⟨history,fun _ => ⟨rfl,rfl⟩⟩
  | some b =>
    refine ⟨?_,by simp⟩
    change restore (accept m) (initial m size) (xs ++ [x]) = .ok b.population
    rw [restore_append history, accept, step]

-- A concrete history records actual ages and key values. Do not equate
-- its records with the finite representatives used for graph exploration.
inductive Reached (m : Flow.Model) (size : Nat) : Population → Prop
  | start : Reached m size (initial m size)
  | step {p x b} : Reached m size p → Host.Permitted m p (representative m p x) →
      batch m p x.index (Host.advance m p[x.index]! x.delay) x.event = .ok (some b) →
      Reached m size b.population

theorem reached {m size xs p}
    (ok : restore (accept m) (initial m size) xs = .ok p) : Reached m size p := by
  refine restore_preserves (P := Reached m size) ?_ .start ok
  intro s x t prior step
  unfold accept at step
  split at step <;> try contradiction
  rename_i h
  cases step
  exact .step prior (admitted h).2.2.1 (admitted h).2.2.2

end Linked
end Fox.Portable
