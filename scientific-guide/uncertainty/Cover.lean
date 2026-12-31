import Std

/- The initialiser sees only I. Later the desk sees Q and its retained
   code M. Hidden branches are demonic and events may be partial. There
   is no update on a read-only event. -/
namespace Online

structure Process (X I Q E A : Type) where
  starts : I → X → Prop
  visible : X → Q
  step : X → E → X → Prop
  writes : Q → E → Bool
  allows : X → A → Prop

variable {X I Q E A M : Type} (p : Process X I Q E A)

inductive Reached (initial : I → M) (update : Q → M → E → M) : X → M → Prop
  | start {i x} (ok : p.starts i x) : Reached initial update x (initial i)
  | next {x m e y} (past : Reached initial update x m) (ok : p.step x e y) :
    Reached initial update y (if p.writes (p.visible x) e then update (p.visible x) m e else m)

def Implements (M : Type) :=
  ∃ (initial : I → M) (update : Q → M → E → M) (answer : Q → M → A),
    ∀ x m, Reached p initial update x m → p.allows x (answer (p.visible x) m)

-- Membership need not be functional. A history may admit several codes.
def Cover (M : Type) :=
  ∃ B : X → M → Prop,
    (∀ i, ∃ m, ∀ x, p.starts i x → B x m) ∧
    (∀ q m, ∃ a, ∀ x, p.visible x = q → B x m → p.allows x a) ∧
    ∀ q m e, ∃ n, ∀ x, p.visible x = q → B x m →
      ∀ y, p.step x e y → B y (if p.writes q e then n else m)

theorem criterion (M : Type) : Implements p M ↔ Cover p M := by
  constructor
  · rintro ⟨initial,update,answer,correct⟩
    refine ⟨Reached p initial update,fun i => ⟨initial i,fun _ h => .start h⟩,?_,?_⟩
    · exact fun q m => ⟨answer q m,by rintro x rfl h; exact correct x m h⟩
    · exact fun q m e => ⟨update q m e,by rintro x rfl h y step; exact .next h step⟩
  · rintro ⟨B,entry,common,closed⟩
    let initial := fun i => (entry i).choose
    let update := fun q m e => (closed q m e).choose
    let answer := fun q m => (common q m).choose
    refine ⟨initial,update,answer,?_⟩
    intro x m h
    apply (common (p.visible x) m).choose_spec x rfl
    induction h with
    | @start i x ok => exact (entry i).choose_spec x ok
    | @next x m e y _ ok ih => exact (closed (p.visible x) m e).choose_spec x rfl ih y ok

#print axioms criterion
end Online
