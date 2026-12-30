import Std

/- A test for finite control. The required reply is specified on histories,
   independently of any proposed state or transition table. Every input
   must have an observation, which can include a refusal. -/
namespace Residual
variable {E O : Type}

abbrev Requirement (E O : Type) := List E → E → O

def Same (f : Requirement E O) (u v : List E) :=
  ∀ (more : List E) (x : E), f (u ++ more) x = f (v ++ more) x

def Cover (f : Requirement E O) :=
  ∃ (names : List String) (save : List E → String),
    (∀ h, save h ∈ names) ∧ ∀ u v, save u = save v → Same f u v

structure Control (E O : Type) where
  names : List String
  start : String
  move : String → E → String
  emit : String → E → O
  initial : start ∈ names
  closed : ∀ s ∈ names, ∀ e, move s e ∈ names

def Control.state (m : Control E O) (h : List E) := h.foldl m.move m.start

def Realizes (m : Control E O) (f : Requirement E O) :=
  ∀ h e, m.emit (m.state h) e = f h e

private theorem snoc {P : List E → Prop} (h : List E)
    (nil : P []) (append_singleton : ∀ l a, P l → P (l ++ [a])) : P h := by
  suffices all : ∀ k : List E, P k.reverse by simpa using all h.reverse
  intro k
  induction k with
  | nil => exact nil
  | cons a l ih => simpa using append_singleton _ a ih

theorem Control.in_names (m : Control E O) (h : List E) : m.state h ∈ m.names := by
  induction h using snoc with
  | nil => exact m.initial
  | append_singleton h e ih =>
    simpa [state,List.foldl_append] using m.closed (m.state h) ih e

theorem characterization (f : Requirement E O) :
    (∃ m, Realizes m f) ↔ Cover f := by
  constructor
  · rintro ⟨m,correct⟩
    refine ⟨m.names, m.state, m.in_names, ?_⟩
    intro u v same more x
    rw [← correct, ← correct (v ++ more) x]
    simp only [Control.state, List.foldl_append] at same ⊢
    rw [same]
  · rintro ⟨names,save,listed,enough⟩
    classical
    -- Codes may preserve irrelevant details. Pick one history per used
    -- code, and send unused codes to an arbitrary valid history.
    let repr (s : String) : List E :=
      if used : ∃ h, save h = s then Classical.choose used else []
    have rep (h : List E) : Same f (repr (save h)) h := by
      apply enough
      have used : ∃ k, save k = save h := ⟨h,rfl⟩
      simp only [repr,dite_eq_left used]
      exact Classical.choose_spec used
    let m : Control E O := {
      names, start := save []
      move := fun s e => save (repr s ++ [e])
      emit := fun s e => f (repr s) e
      initial := listed []
      closed := fun _ _ _ => listed _ }
    have inv (h : List E) : Same f (repr (m.state h)) h := by
      induction h using snoc with
      | nil => exact rep []
      | append_singleton h e ih =>
        intro tail x
        rw [show m.state (h ++ [e]) = save (repr (m.state h) ++ [e]) by
          simp [Control.state,List.foldl_append,m]]
        rw [rep _ tail x]
        simpa [List.append_assoc] using ih (e :: tail) x
    refine ⟨m, fun h e => ?_⟩
    simpa using inv h [] e

/- A family whose distinct elements can each be distinguished by continuing
   both with the same suffix needs at least that many different saved codes. -/
theorem unbounded {f : Requirement E O} (h : Nat → List E)
    (apart : ∀ i j, Same f (h i) (h j) → i = j) : ¬ Cover f := by
  rintro ⟨names,save,listed,enough⟩
  let code := fun i => save (h i)
  have inject : Function.Injective code := fun i j eq => apart i j (enough _ _ eq)
  have unique : ((List.range (names.length + 1)).map code).Nodup :=
    List.Pairwise.map code (fun _ _ hne eq => hne (inject eq)) List.nodup_range
  have inside : (List.range (names.length + 1)).map code ⊆ names := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact listed _
  have bad := unique.length_le_of_subset inside
  simp at bad
  omega

#print axioms characterization
#print axioms unbounded
end Residual
