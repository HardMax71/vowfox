import OpenCase
import ClockStudy

namespace Released
open Fox ClockModel Identification
open ClockStudy (row)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- All experiments run on a copy. The harness sees the record, the tree
    sees only the disposition, reason and requested work. -/
def drive (p : Program) : {n : Nat} → Tree n → Record → Option (List Obs × Record)
  | _, .stop, x => some ([], x)
  | _, .ask e k, x => do
    let a ← (decideStep p x (port e)).toOption
    let rest ← drive p (k (visible a)) (a.after x)
    return (visible a :: rest.1, rest.2)

def execute (p : Program) {n : Nat} (t : Tree n) (x : Record) :=
  (drive p t x).map Prod.fst

def Faithful (p : Program) :=
  ∀ (s : State) (x : Record), represents row s x → ∀ es : List Request,
    run p x (es.map port) = .ok (expected row s es)

theorem drive_correct {p : Program} (fp : Faithful p) {n : Nat} (t : Tree n)
    (s : State) (x : Record) (sx : represents row s x) :
    ∃ y, drive p t x = some (trace t s, y) ∧ represents row (finish t s) y := by
  induction t generalizing s x with
  | stop => exact ⟨x, rfl, sx⟩
  | ask e k ih =>
    have stepEq : decideStep p x (port e) = .ok (answer row s e) := by
      have h := fp s x sx [e]
      cases a : decideStep p x (port e) <;>
        simp [run,expected,a,Bind.bind,Except.bind,Pure.pure,Except.pure] at h ⊢
      exact h
    have sameObs : visible (answer row s e) = output s e := by
      unfold output answer
      cases ClockModel.step s e <;> rfl
    obtain ⟨y, logs, endState⟩ := ih (output s e) _ _ (preserves row s x sx e)
    refine ⟨y, ?_, endState⟩
    simp only [drive, stepEq, Except.toOption, trace, Bind.bind, Option.bind, sameObs,
      logs, Pure.pure]

theorem follows {p : Program} (fp : Faithful p) {n : Nat} (t : Tree n)
    (s : State) (x : Record) (sx : represents row s x) :
    execute p t x = some (trace t s) := by
  obtain ⟨_, logs, _⟩ := drive_correct fp t s x sx
  rw [execute, logs]
  rfl

theorem reflects {p : Program} (fp : Faithful p) {n : Nat} (t : Tree n)
    (inj : Function.Injective (fun s => execute p t (row s))) :
    Function.Injective (trace t) := by
  intro s u eq
  apply inj
  change execute p t (row s) = execute p t (row u)
  rw [follows fp t s _ (.inl rfl), follows fp t u _ (.inl rfl), eq]

theorem expiry {p : Program} (fp : Faithful p) {n : Nat} (t : Tree n)
    (inj : Function.Injective (fun s => execute p t (row s))) (q : Phase)
    (a : Fin 20) (short : a.val < 19) :
    ∃ log, drive p t (row (.live q a)) = some (log, row .miss) := by
  obtain ⟨y, runEq, endState⟩ := drive_correct fp t (.live q a) _ (.inl rfl)
  rw [mustExpire t (reflects fp t inj) q a short] at endState
  have eq := endState.resolve_right (by simp [initial])
  exact ⟨_, eq ▸ runEq⟩

theorem maximal {p : Program} (fp : Faithful p) (q : Phase) :
    ∃ log, drive p (preset probe) (row (.live q 19)) = some (log, row (.live .B 0)) := by
  obtain ⟨y, runEq, endState⟩ := drive_correct fp (preset probe) (.live q 19) _ (.inl rfl)
  rw [fullAllowance q] at endState
  have eq := endState.resolve_right (by simp [initial])
  exact ⟨_, eq ▸ runEq⟩

/-- The witness is the program obtained from the supplied Vowfox source. -/
theorem result :
    Generated.inputLines.map (String.intercalate "\n") = [ClockStudy.sourceText] ∧
    Parser.DerivedFiles Generated.inputLines Generated.parsed ∧
    ∃ p, Source.exampleProgram Generated.parsed = .ok p ∧ Correct p ∧
      (∀ s x, represents row s x →
        execute p (preset probe) x = some (logOf s probe)) ∧
      (∀ n (t : Tree n),
        Function.Injective (fun s => execute p t (row s)) → 22 ≤ n) ∧
      (∀ n (t : Tree n), Function.Injective (fun s => execute p t (row s)) →
        ∀ q (a : Fin 20), a.val < 19 →
          ∃ log, drive p t (row (.live q a)) = some (log, row .miss)) ∧
      (∀ q, ∃ log, drive p (preset probe) (row (.live q 19)) = some (log, row (.live .B 0))) ∧
      (∀ n (t : Tree n), execute p t (bare "fresh") = execute p t (row initial)) := by
  obtain ⟨src, parsed, p, compiled, correct, fp⟩ := ClockStudy.result
  refine ⟨src, parsed, p, compiled, correct, ?_, ?_, ?_, maximal fp, ?_⟩
  · intro s x sx
    rw [follows fp _ s x sx, preset_trace]
  · intro n t inj
    exact lower t (reflects fp t inj)
  · intro n t inj q
    exact expiry fp t inj q
  · intro n t
    rw [follows fp t initial _ (.inr ⟨rfl,rfl⟩), follows fp t initial _ (.inl rfl)]

#print axioms drive_correct
#print axioms follows
#print axioms result
end Released
