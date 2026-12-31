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

namespace Rotation
variable {T : Type} (rotate : T → T)

-- none is a flexible mandate. Every mandatory team has a distinct answer.
def duty : Process (Option T) (Option T) Unit Unit T where
  starts i x := x = i
  visible _ := ()
  step x _ y := y = x.map rotate
  writes _ _ := true
  allows x a := ∀ t, x = some t → a = t

theorem enough (first : T) : Cover (duty rotate) T := by
  refine ⟨fun x m => ∀ t, x = some t → m = t,?_,?_,?_⟩
  · intro i
    refine ⟨i.getD first,?_⟩
    rintro x (h : x = i) t ht
    rw [← h,ht]
    rfl
  · exact fun _ m => ⟨m,fun _ _ h => h⟩
  · intro _ m _
    refine ⟨rotate m,?_⟩
    rintro x _ h y (hy : y = x.map rotate) t ht
    subst y
    cases x with
    | none => contradiction
    | some a =>
      change rotate m = t
      rw [h a rfl]
      exact Option.some.inj ht

theorem necessary (h : Cover (duty rotate) M) : ∃ f : T → M, Function.Injective f := by
  obtain ⟨_,entry,common,_⟩ := h
  refine ⟨fun t => (entry (some t)).choose,?_⟩
  intro t u same
  obtain ⟨a,ok⟩ := common () (entry (some t)).choose
  have ht := (entry (some t)).choose_spec (some t) rfl
  have hu := (entry (some u)).choose_spec (some u) rfl
  dsimp only at same
  rw [← same] at hu
  exact (ok _ rfl ht t rfl).symm.trans (ok _ rfl hu u rfl)

-- With a fixed partition the flexible mandate cannot share a code
-- with any team that moves on the next rotation.
theorem fixed (moves : ∀ t, rotate t ≠ t) (encode : Option T → M)
    (answer : M → T) (update : M → M)
    (read : ∀ t, answer (encode (some t)) = t)
    (step : ∀ x, update (encode x) = encode (x.map rotate)) :
    Function.Injective encode := by
  have apart (t : T) : encode none ≠ encode (some t) := by
    intro same
    have eq := congrArg update same
    rw [step,step] at eq
    change encode none = encode (some (rotate t)) at eq
    have bad := congrArg answer (eq.symm.trans same)
    rw [read,read] at bad
    exact moves t bad
  rintro (_|a) (_|b) h
  · rfl
  · exact (apart b h).elim
  · exact (apart a h.symm).elim
  · exact congrArg some ((read a).symm.trans ((congrArg answer h).trans (read b)))

end Rotation

namespace Countdown

-- At two or more periods either desk can act. In the last period a
-- supervisor must act. On expiry the ordinary desk takes over permanently.
def review (source : I → Nat) : Process Nat I Unit Unit Bool where
  starts i x := x = source i
  visible _ := ()
  step x _ y := y = x - 1
  writes _ _ := true
  allows x a := (x = 0 → a = false) ∧ (x = 1 → a = true)

theorem today (source : I → Nat) :
    (∀ x, (review source).allows x (decide (x = 1))) ∧
    ¬ ∃ a, ∀ x, (review source).allows x a := by
  constructor
  · intro x
    exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  · rintro ⟨a,ok⟩
    exact Bool.false_ne_true (((ok 0).1 rfl).symm.trans ((ok 1).2 rfl))

theorem necessary {source : I → Nat} (inj : Function.Injective source)
    (h : Cover (review source) M) : ∃ f : I → M, Function.Injective f := by
  obtain ⟨B,entry,common,closed⟩ := h
  have apart {x y m} (lt : x < y) (a : B x m) (b : B y m) : False := by
    have ticks (k : Nat) : ∃ n, B (x-k) n ∧ B (y-k) n := by
      induction k with
      | zero => exact ⟨m,a,b⟩
      | succ k ih =>
        obtain ⟨n,l,r⟩ := ih
        obtain ⟨z,next⟩ := closed () n ()
        exact ⟨z,next _ rfl l _ (show x-(k+1) = x-k-1 by omega),
          next _ rfl r _ (show y-(k+1) = y-k-1 by omega)⟩
    obtain ⟨n,l,r⟩ := ticks (y-1)
    obtain ⟨_,allowed⟩ := common () n
    exact Bool.false_ne_true (((allowed _ rfl l).1 (by omega)).symm.trans
      ((allowed _ rfl r).2 (by omega)))
  refine ⟨fun i => (entry i).choose,?_⟩
  intro i j eq
  have left := (entry i).choose_spec (source i) rfl
  have right := (entry j).choose_spec (source j) rfl
  dsimp only at eq
  rw [← eq] at right
  exact inj (Nat.le_antisymm (Nat.le_of_not_lt fun lt => apart lt right left)
    (Nat.le_of_not_lt fun lt => apart lt left right))

theorem enough (n : Nat) : Cover (review (fun i : Fin (n+1) => i.val)) (Fin (n+1)) := by
  refine ⟨fun x m => x = m.val,fun i => ⟨i,fun _ h => h⟩,?_,?_⟩
  · intro _ m
    refine ⟨decide (m.val = 1),?_⟩
    rintro _ _ rfl
    exact (today _).1 _
  · intro _ m _
    refine ⟨⟨m.val - 1,by omega⟩,?_⟩
    rintro _ _ rfl _ h
    exact h

end Countdown

#print axioms Rotation.enough
#print axioms Rotation.necessary
#print axioms Rotation.fixed
#print axioms Countdown.necessary
#print axioms Countdown.enough
end Online
