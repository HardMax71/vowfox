import Std

/- The old record is fixed. An extra field may be initialized from the
   entering history and updated on commits. At every boundary the record
   and extra field must suffice to recover the prescribed migration value. -/
namespace Retention

structure Process (X Q E V : Type) where
  step : X → E → X
  target : X → V
  record : X → Q
  next : Q → E → Q
  write : Q → E → Bool
  projects : ∀ x e, record (step x e) = next (record x) e
  stays : ∀ q e, write q e = false → next q e = q

variable {X Q E V M : Type} (p : Process X Q E V)

/-- The target at every possible future boundary, including the present. -/
def future (x : X) : List E → V
  | [] => p.target x
  | e :: w => future (p.step x e) w

/-- Distinct functions at one record are the information that must be retained. -/
def Residual (q : Q) :=
  { f : List E → V // ∃ x, p.record x = q ∧ future p x = f }

def atState (x : X) : Residual p (p.record x) :=
  ⟨future p x, x, rfl, rfl⟩

/-- A commit may read only the old record, field and request.
    A refusal bypasses the update. -/
def observe (update : Q → M → E → M) (read : Q → M → V)
    (q : Q) (m : M) : List E → V
  | [] => read q m
  | e :: w =>
    let m' := if p.write q e then update q m e else m
    observe update read (p.next q e) m' w

def Implementable (M : Type) : Prop :=
  ∃ (init : X → M) (update : Q → M → E → M) (read : Q → M → V),
    ∀ x w, observe p update read (p.record x) (init x) w = future p x w

def Stable : Prop :=
  ∀ x e, p.write (p.record x) e = false → future p (p.step x e) = future p x

def Fits (M : Type) : Prop :=
  ∀ q, ∃ code : Residual p q → M, Function.Injective code

private theorem necessary (h : Implementable p M) : Stable p ∧ Fits p M := by
  obtain ⟨init, update, read, correct⟩ := h
  constructor
  · intro x e refused
    funext w
    have same := correct x (e :: w)
    simpa [observe, future, refused, p.stays _ _ refused, correct] using same.symm
  · intro q
    let pick (r : Residual p q) := r.property.choose
    have spec (r : Residual p q) :
        p.record (pick r) = q ∧ future p (pick r) = r.val :=
      r.property.choose_spec
    refine ⟨fun r => init (pick r), ?_⟩
    intro r s same
    change init (pick r) = init (pick s) at same
    apply Subtype.ext
    funext w
    rw [← (spec r).2, ← (spec s).2, ← correct, ← correct,
        (spec r).1, (spec s).1, same]

private theorem sufficient [Nonempty X] (fixed : Stable p) (fits : Fits p M) :
    Implementable p M := by
  let code := fun q => (fits q).choose
  let init (x : X) := code (p.record x) (atState p x)
  have codes (x y : X) (eq : p.record x = p.record y) :
      init x = init y ↔ future p x = future p y := by
    have same : ∀ (q q' : Q) (r : Residual p q) (s : Residual p q'), q = q' →
        (code q r = code q' s ↔ r.val = s.val) := by
      rintro q _ r s rfl
      exact ⟨fun h => congrArg Subtype.val ((fits q).choose_spec h),
             fun h => congrArg (code q) (Subtype.ext h)⟩
    exact same _ _ (atState p x) (atState p y) eq
  -- Pick any representative at a valid pair, and an arbitrary default elsewhere.
  let pick (q : Q) (m : M) := Classical.epsilon (fun x => p.record x = q ∧ init x = m)
  have spec (x : X) :
      let y := pick (p.record x) (init x)
      p.record y = p.record x ∧ future p y = future p x := by
    have h : p.record (pick (p.record x) (init x)) = p.record x ∧
        init (pick (p.record x) (init x)) = init x :=
      Classical.epsilon_spec (p := fun y => p.record y = p.record x ∧ init y = init x) ⟨x, rfl, rfl⟩
    exact ⟨h.1, (codes _ _ h.1).mp h.2⟩
  let update (q : Q) (m : M) (e : E) := init (p.step (pick q m) e)
  let read (q : Q) (m : M) := p.target (pick q m)
  have advance (x : X) (e : E) :
      (if p.write (p.record x) e then update (p.record x) (init x) e else init x) =
        init (p.step x e) := by
    cases hw : p.write (p.record x) e with
    | false =>
      have hold : p.record (p.step x e) = p.record x :=
        (p.projects x e).trans (p.stays _ _ hw)
      exact ((codes _ _ hold).mpr (fixed x e hw)).symm
    | true =>
      let y := pick (p.record x) (init x)
      have proj : p.record (p.step y e) = p.record (p.step x e) := by
        rw [p.projects, p.projects, show p.record y = p.record x from (spec x).1]
      apply (codes _ _ proj).mpr
      funext w
      exact congrFun (spec x).2 (e :: w)
  refine ⟨init, update, read, ?_⟩
  intro x w
  induction w generalizing x with
  | nil => exact congrFun (spec x).2 []
  | cons e w ih =>
    simp only [observe, advance, ← p.projects, ih, future]

/-- At each old record the field needs one value per residual. Values may be
    reused across different records. No amount of space repairs an unstable
    refusal. The existence direction uses classical choice, even for infinite X. -/
theorem criterion [Nonempty X] (M : Type) :
    Implementable p M ↔ Stable p ∧ Fits p M :=
  ⟨necessary p, fun h => sufficient p h.1 h.2⟩

#print axioms criterion
end Retention
