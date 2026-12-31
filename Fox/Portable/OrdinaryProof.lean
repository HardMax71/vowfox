import Fox.Portable.Call
import Fox.Application.Conformance

/- The decoder and renderer define the wire format. In between, every
   successful ordinary call must take exactly a permitted source turn.
   A late refusal can still carry work from an earlier expiry in that turn.
   No statement here establishes that a supplied frame is authentic. -/
namespace Fox.Portable.OrdinaryProof
open CLI
open Lean (Json)

variable {p : DecisionPolicy}

/-- For each admitted reading the same ordered answers, work and saved
    frame are possible. Age carries forward only if entry time stayed zero. -/
def Uniform (q : DecodedTurn p) (t : Conformance.Batch) : Prop :=
  ∀ r, q.bounds = some r → ∀ n, r.low ≤ n → n ≤ r.high →
    ∃ actual, Conformance.Allows p.program {frame := q.frame} n q.input actual ∧
      actual.frame = t.frame ∧ actual.answers = t.answers ∧
      n - actual.entered = (if t.entered = 0 then n else 0)

/-- Explanations use the same source turn. Rendering is a separate premise,
    including any failure to encode the frame or provide an explanation. -/
def Agrees (p : DecisionPolicy) (explain : Bool) (raw reply : Json) : Prop :=
  ∃ q t, decodeTurn p raw = .ok q ∧
    Conformance.Allows p.program {frame := q.frame} q.age q.input t ∧
    Uniform q t ∧ renderTurn p explain q t = .ok reply

private theorem allows (correct : Fox.Correct p.program) (machine : p.machine = p.program.runtime)
    (q : DecodedTurn p) (n : Nat) (t : Conformance.Batch) :
    Runtime.turn p.machine {frame := q.frame} n q.input = some t ↔
      Conformance.Allows p.program {frame := q.frame} n q.input t := by
  rw [machine]
  exact Conformance.turn_iff correct _ _ _ _

private theorem uniform (correct : Fox.Correct p.program) (machine : p.machine = p.program.runtime)
    {q : DecodedTurn p} {t : Conformance.Batch}
    (ok : Runtime.turn p.machine {frame := q.frame} q.age q.input = some t) : Uniform q t := by
  intro r bounds n lo hi
  obtain ⟨age,d,timer,clear⟩ := q.admitted r bounds
  rw [age] at ok
  obtain ⟨actual,turn,full⟩ := ClockWindow.uniform p.machine q.frame q.input r d timer clear t ok n lo hi
  exact ⟨actual,(allows correct machine q n actual).mp turn,full⟩

theorem decide_iff (correct : Fox.Correct p.program) (machine : p.machine = p.program.runtime)
    (explain : Bool) (raw reply : Json) :
    (Policy.ordinary p).decide raw explain = .ok reply ↔ Agrees p explain raw reply := by
  change CLI.decide p explain raw = .ok reply ↔ _
  unfold CLI.decide decideTurn
  constructor
  · intro done
    cases decoded : decodeTurn p raw with
    | error => simp [decoded,Bind.bind,Except.bind,Except.map] at done
    | ok q =>
      cases turn : Runtime.turn p.machine {frame := q.frame} q.age q.input with
      | none => simp [decoded,turn,Bind.bind,Except.bind,Except.map] at done
      | some t =>
        refine ⟨q,t,decoded,(allows correct machine q q.age t).mp turn,uniform correct machine turn,?_⟩
        cases rendered : renderTurn p explain q t <;>
          simp [decoded,turn,rendered,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure] at done ⊢
        exact done
  · rintro ⟨q,t,decoded,allowed,_,rendered⟩
    rw [decoded]
    have turn := (allows correct machine q q.age t).mpr allowed
    simp [turn,rendered,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure]

end Fox.Portable.OrdinaryProof
