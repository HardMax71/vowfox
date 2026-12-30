import Std

/- A helper supplies one observation before a single decision.
   Its possible messages are fixed independently of the desired action.
   Every message it may supply has to work. A timeout, if possible, is
   another message. The helper does not change the world. -/
namespace Helpers

structure Provider (X V Z : Type) where
  view : X → V
  gives : X → Z → Prop
  available : ∀ x, ∃ z, gives x z

variable {X V Z A : Type} (p : Provider X V Z)

/-- A legal move must be selected for each world. -/
def Raw (legal : X → A → Prop) :=
  ∃ f : V → A, ∀ x, legal x (f (p.view x))

def Informed (legal : X → A → Prop) :=
  ∃ g : V → Z → A, ∀ x z, p.gives x z → legal x (g (p.view x) z)

/-- A single value is required in each world. With A = Action → Prop
    the value is the entire menu. -/
def Computes (value : X → A) := Raw p (fun x a => a = value x)
def Reads (value : X → A) := Informed p (fun x a => a = value x)

/-- A common representative can be substituted on every inhabited view.
    No obligation is imposed on unreachable views. -/
def Common := ∀ x, ∃ z, ∀ y, p.view y = p.view x → p.gives y z

/-- Two worlds in one view can be confused by at least one message. -/
def Overlap (x y : X) :=
  p.view x = p.view y ∧ ∃ z, p.gives x z ∧ p.gives y z

inductive Chain : X → X → Prop where
  | here (x) : Chain x x
  | more {x y t} : Chain x y → Overlap p y t → Chain x t

def Connected := ∀ x y, p.view x = p.view y → Chain p x y

/-- The nonempty message type lets a total implementation pick a default
    for an unreachable view. All values are checked at reachable views. -/
theorem substitute [Nonempty Z] :
    Common p ↔ ∃ z : V → Z, ∀ x, p.gives x (z (p.view x)) := by
  classical
  constructor
  · intro h
    have choices : ∀ v, ∃ z, ∀ x, p.view x = v → p.gives x z := by
      intro v
      by_cases existsView : ∃ x, p.view x = v
      · obtain ⟨x,rfl⟩ := existsView
        exact h x
      · exact ⟨Classical.choice (inferInstance : Nonempty Z), fun x eq => (existsView ⟨x,eq⟩).elim⟩
    exact ⟨fun v => Classical.choose (choices v),
      fun x => Classical.choose_spec (choices (p.view x)) x rfl⟩
  · rintro ⟨z,ok⟩ x
    exact ⟨z (p.view x), fun y eq => eq ▸ ok y⟩

/-- Pointwise substitution. To conclude that an actual rule language
    suffices, this composite must have a well-typed expression there. -/
theorem inline_safe (z : V → Z) (valid : ∀ x, p.gives x (z (p.view x)))
    (legal : X → A → Prop) (g : V → Z → A)
    (ok : ∀ x a, p.gives x a → legal x (g (p.view x) a)) :
    ∀ x, legal x ((fun v => g v (z v)) (p.view x)) :=
  fun x => ok x _ (valid x)

/-- Universal selection equivalence, allowing arbitrary action types.
    For necessity the action type is the message type itself. -/
theorem safe_iff [Nonempty Z] :
    (∀ (A : Type) (legal : X → A → Prop), Informed p legal → Raw p legal) ↔
      Common p := by
  constructor
  · intro h
    exact (substitute p).mpr (h Z p.gives ⟨fun _ z => z, fun _ _ g => g⟩)
  · intro h A legal
    rintro ⟨g,ok⟩
    obtain ⟨z,hz⟩ := (substitute p).mp h
    exact ⟨fun v => g v (z v), inline_safe p z hz legal g ok⟩

variable {p}
theorem Chain.trans {x y t : X} (xy : Chain p x y) (yt : Chain p y t) :
    Chain p x t := by
  induction yt with
  | here => exact xy
  | more _ edge ih => exact .more ih edge

theorem Chain.symm {x y : X} (xy : Chain p x y) : Chain p y x := by
  induction xy with
  | here => exact .here _
  | more _ edge ih =>
    obtain ⟨v,z,a,b⟩ := edge
    exact (Chain.more (.here _) ⟨v.symm,z,b,a⟩).trans ih

theorem Chain.agree {x y : X} (xy : Chain p x y)
    {value : X → A} (ok : Reads p value) : value x = value y := by
  obtain ⟨g,good⟩ := ok
  induction xy with
  | here => rfl
  | more _ edge ih =>
    obtain ⟨v,z,a,b⟩ := edge
    exact ih.trans (((good _ z a).symm.trans (congrArg (fun u => g u z) v)).trans (good _ z b))

variable (p)
/-- An informed observer can always recover the component of a world,
    represented as the set of vertices reachable from it. -/
theorem component : Reads p (fun x => Chain p x) := by
  refine ⟨fun v z t => ∃ y, p.view y = v ∧ p.gives y z ∧ Chain p y t, ?_⟩
  intro x z hx
  funext t
  apply propext
  constructor
  · rintro ⟨y,vy,hy,yt⟩
    exact (Chain.more (.here _) ⟨vy.symm,z,hx,hy⟩).trans yt
  · exact fun xt => ⟨x,rfl,hx,xt⟩

/-- Exact recovery, including recovery of the whole permitted menu.
    An inaccessible view can use an arbitrary output of the existing
    decoder. No pointwise common message is needed for reachable views. -/
theorem exact_iff [Nonempty Z] :
    (∀ (A : Type) (value : X → A), Reads p value → Computes p value) ↔
      Connected p := by
  classical
  constructor
  · intro h x y eq
    obtain ⟨f,ok⟩ := h _ _ (component p)
    have same : Chain p x = Chain p y :=
      ((ok x).symm.trans (congrArg f eq)).trans (ok y)
    rw [same]
    exact .here _
  · intro connected A value ok
    obtain ⟨g,hg⟩ := ok
    have choose : ∀ v, ∃ a, ∀ x, p.view x = v → a = value x := by
      intro v
      by_cases existsView : ∃ x, p.view x = v
      · obtain ⟨x,rfl⟩ := existsView
        exact ⟨value x, fun y eq => (connected x y eq.symm).agree ⟨g,hg⟩⟩
      · exact ⟨g v (Classical.choice (inferInstance : Nonempty Z)), fun x eq => (existsView ⟨x,eq⟩).elim⟩
    exact ⟨fun v => Classical.choose (choose v),
      fun x => Classical.choose_spec (choose (p.view x)) x rfl⟩

theorem common_connected (h : Common p) : Connected p := by
  intro x y he
  obtain ⟨z,hz⟩ := h x
  exact .more (.here _) ⟨he,z,hz x rfl,hz y he.symm⟩

private theorem shared : ∀ i j : Fin 3, ∃ z : Fin 3, i ≠ z ∧ j ≠ z := by decide

def triangle : Provider (Fin 3) Unit (Fin 3) where
  view := fun _ => ()
  gives := fun i z => i ≠ z
  available := fun i => (shared i i).imp fun _ h => h.1

theorem separation : Connected triangle ∧ ¬ Common triangle := by
  constructor
  · intro x y _
    exact .more (.here _) ⟨rfl,shared x y⟩
  · intro h
    obtain ⟨z,hz⟩ := h 0
    exact hz z rfl rfl

#print axioms safe_iff
#print axioms exact_iff
#print axioms separation
/-- Denotable decision functions are indexed by their input and result types.
    Syntax and size constraints enter only through that denotation. -/
abbrev Allowed := (I O : Type) → (I → O) → Prop

def Admits (d : Allowed) (legal : X → A → Prop) :=
  ∃ f : V → A, d V A f ∧ ∀ x, legal x (f (p.view x))

def AdmitsWith (d : Allowed) (legal : X → A → Prop) :=
  ∃ f : V × Z → A, d (V × Z) A f ∧
    ∀ x z, p.gives x z → legal x (f (p.view x,z))

/-- The witness must be expressible in the chosen language. Echo is
    required only at this interface. The inlining premise is substantive,
    e.g. a bound on term size may violate it. -/
theorem syntax_iff (d : Allowed)
    (echo : d (V × Z) Z Prod.snd)
    (compose : ∀ (A : Type) (z : V → Z) (f : V × Z → A),
      d V Z z → d (V × Z) A f → d V A (fun v => f (v,z v))) :
    (∀ (A : Type) (legal : X → A → Prop), AdmitsWith p d legal → Admits p d legal) ↔
      ∃ z : V → Z, d V Z z ∧ ∀ x, p.gives x (z (p.view x)) := by
  constructor
  · intro h
    exact h Z p.gives ⟨Prod.snd,echo,fun _ _ h => h⟩
  · rintro ⟨z,term,ok⟩ A legal ⟨f,code,safe⟩
    exact ⟨_,compose A z f term code,fun x => safe x _ (ok x)⟩

#print axioms syntax_iff

/-- For a deterministic helper this also gives the exact-value criterion. -/
theorem deterministic_iff (d : Allowed) (feature : X → Z)
    (single : ∀ x z, p.gives x z ↔ z = feature x)
    (echo : d (V × Z) Z Prod.snd)
    (compose : ∀ (A : Type) (z : V → Z) (f : V × Z → A),
      d V Z z → d (V × Z) A f → d V A (fun v => f (v,z v))) :
    (∀ (A : Type) (value : X → A),
      AdmitsWith p d (fun x a => a = value x) → Admits p d (fun x a => a = value x)) ↔
      ∃ z : V → Z, d V Z z ∧ ∀ x, z (p.view x) = feature x := by
  constructor
  · intro h
    exact h Z feature ⟨Prod.snd,echo,fun x z g => (single x z).mp g⟩
  · rintro ⟨z,term,ok⟩ A value
    exact (syntax_iff p d echo compose).mpr
      ⟨z,term,fun x => (single x _).mpr (ok x)⟩ A (fun x a => a = value x)

#print axioms deterministic_iff
end Helpers
