import Fox.Migration.Simulation

/- A desk which must write the public record itself. Each edge represents
   an external possibility that the answer cannot select away. An absent
   edge imposes no requirement. A refusal must be required explicitly. -/
namespace RecordDecision
open Fox Fox.Migration

structure Requirement (X I Q E W : Type) where
  starts : I → X → Prop
  visible : X → Q
  step : X → E → X → Prop
  allows : X → E → X → Result Q W → Prop

variable {X I Q E W M : Type} (p : Requirement X I Q E W)

-- The type of Runtime.Machine.run, before timing, undo or other host actions.
abbrev Run (Q M E W : Type) := Q × M → E → Option (Result (Q × M) W)

inductive Reached (initial : I → Q × M) (run : Run Q M E W) : X → Q × M → Prop
  | start {i x} (ok : p.starts i x) : Reached initial run x (initial i)
  | next {x s e y o} (past : Reached initial run x s) (edge : p.step x e y)
      (decided : run s e = some o) : Reached initial run y (o.after s)

def Realises (initial : I → Q × M) (run : Run Q M E W) :=
  ∀ x s, Reached p initial run x s →
    p.visible x = s.1 ∧ ∀ e y, p.step x e y →
      ∃ o, run s e = some o ∧ p.allows x e y (Simulation.answer Prod.fst o)

def Closed (M : Type) :=
  ∃ B : X → Q × M → Prop,
    (∀ i, ∃ s, ∀ x, p.starts i x → B x s) ∧
    (∀ x s, B x s → p.visible x = s.1) ∧
    ∀ s e, ∃ o : Result (Q × M) W, ∀ x, B x s → ∀ y, p.step x e y →
      p.allows x e y (Simulation.answer Prod.fst o) ∧ B y (o.after s)

theorem criterion (M : Type) :
    (∃ (initial : I → Q × M) (run : Run Q M E W), Realises p initial run) ↔ Closed p M := by
  constructor
  · rintro ⟨initial,run,ok⟩
    refine ⟨Reached p initial run,fun i => ⟨initial i,fun _ h => .start h⟩,
      fun x s h => (ok x s h).1,?_⟩
    intro s e
    -- Supply an arbitrary result only in unused cells.
    refine ⟨(run s e).getD (.reject ""),?_⟩
    intro x h y edge
    obtain ⟨o,ho,allows⟩ := (ok x s h).2 e y edge
    rw [ho]
    exact ⟨allows,.next h edge ho⟩
  · rintro ⟨B,entry,projection,cell⟩
    let initial := fun i => (entry i).choose
    let run : Run Q M E W := fun s e => some (cell s e).choose
    refine ⟨initial,run,?_⟩
    intro x s h
    have mem : B x s := by
      induction h with
      | @start i x ok => exact (entry i).choose_spec x ok
      | @next x s e y o _ edge eq ih =>
        have same : (cell s e).choose = o := Option.some.inj eq
        rw [← same]
        exact ((cell s e).choose_spec x ih y edge).2
    exact ⟨projection x s mem,fun e y edge =>
      ⟨_,rfl,((cell s e).choose_spec x mem y edge).1⟩⟩

/-- Two external outcomes of the same call must agree on the new visible
    record, even if the decision has arbitrarily much private memory. -/
theorem oneRecord {initial : I → Q × M} {run : Run Q M E W}
    (ok : Realises p initial run) {x s e y z} (h : Reached p initial run x s)
    (a : p.step x e y) (b : p.step x e z) : p.visible y = p.visible z := by
  obtain ⟨_,eq,_⟩ := (ok x s h).2 e y a
  exact (ok _ _ (.next h a eq)).1.trans (ok _ _ (.next h b eq)).1.symm

-- Every value is a record in the same untimed stage. Undo is disabled.
def machine (run : Run Q M E W) : Runtime.Machine (Q × M) E W where
  run := run
  reversible _ _ := false
  sameStage _ _ := true
  canUndo := false

/-- An ordinary event carries the exact selected answer and post-record
    through the runtime. In particular a rejection leaves both fields alone. -/
theorem event (run : Run Q M E W) (s : Q × M) (e : E) (now : Nat) :
    Runtime.turn (machine run) {frame := ⟨s,[]⟩} now (.event e) =
      (run s e).map (fun o => ⟨⟨o.after s,[]⟩,0,[o]⟩) := by
  cases h : run s e with
  | none => simp [Runtime.turn,Runtime.expire,Timed.due,machine,Runtime.step,h]
  | some o =>
    cases o <;> simp [Runtime.turn,Runtime.expire,Timed.due,machine,Runtime.step,
      h,guard,applyResult,Result.after]

-- A decision may say anything, but the desk is asked to record an
-- unreported external verdict. Even knowing the previous verdict fails.
def hidden : Requirement Bool Unit Bool Unit Unit where
  starts _ x := x = false
  visible := id
  step _ _ _ := True
  allows _ _ _ _ := True

theorem impossible (M : Type) : ¬ Closed hidden M := by
  intro cover
  obtain ⟨_,_,ok⟩ := (criterion hidden M).mpr cover
  have wrong : false = true := oneRecord hidden ok (x := false) (e := ())
    (y := false) (z := true) (.start (i := ()) rfl) trivial trivial
  contradiction

-- If the external verdict arrives as data, one code suffices.
def reported : Requirement Bool Unit Bool Bool Unit where
  starts _ x := x = false
  visible := id
  step _ e y := y = e
  allows _ _ y o := o = .commit y []

theorem possible : Closed reported Unit := by
  refine ⟨fun x s => x = s.1,fun _ => ⟨(false,()),fun _ h => h⟩,
    fun _ _ h => h,fun _ e => ⟨.commit (e,()) [],?_⟩⟩
  intro _ _ y h
  change y = e at h
  subst y
  exact ⟨rfl,rfl⟩

-- The second attempt must escalate. The first is required to refuse.
-- Even if the desk sees the first call, it cannot save a bit on rejection.
def retry : Requirement Bool Unit Unit Unit Unit where
  starts _ x := x = false
  visible _ := ()
  step _ _ y := y = true
  allows x _ _ o := o = .reject (if x then "Escalate" else "Denied")

theorem refusal (M : Type) : ¬ Closed retry M := by
  rintro ⟨B,entry,_,cell⟩
  obtain ⟨s,init⟩ := entry ()
  obtain ⟨o,ok⟩ := cell s ()
  obtain ⟨answer,kept⟩ := ok false (init false rfl) true rfl
  cases o with
  | commit _ _ => cases answer
  | reject reason =>
    have second := (ok true kept true rfl).1
    simp [retry,Simulation.answer] at answer second
    simp [answer] at second

#print axioms event
#print axioms refusal
#print axioms criterion
#print axioms impossible
#print axioms possible
end RecordDecision
