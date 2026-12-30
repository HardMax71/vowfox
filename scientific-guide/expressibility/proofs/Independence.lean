import Std

/- The label includes the occurrence's requests and answers. The step
   relation may be nondeterministic. Its domain is the states under audit. -/
namespace Independence
variable {X E I : Type} (step : X → E → X → Prop) (owns : I → E → Bool)

inductive Run : X → List E → X → Prop
  | empty (x) : Run x [] x
  | more {x y z a w} : step x a y → Run y w z → Run x (a :: w) z

def view (i : I) (w : List E) := w.filter (owns i)
def Same (u v : List E) := ∀ i, view owns i u = view owns i v
def Separate (a b : E) := ∀ i, owns i a → owns i b = false
def Visible := ∀ a, ∃ i, owns i a

def Squares := ∀ x y z a b, Separate owns a b →
  step x a y → step y b z → ∃ t, step x b t ∧ step t a z

def Closed := ∀ x u v z, Same owns u v → Run step x u z → Run step x v z

theorem local_test (h : Closed step owns) : Squares step owns := by
  intro x y z a b sep first second
  have eq : Same owns [a,b] [b,a] := by
    intro i
    cases ha : owns i a with
    | false => cases hb : owns i b <;> simp [view,ha,hb]
    | true => simp [view,ha,sep i ha]
  have r := h x _ _ z eq (.more first (.more second (.empty z)))
  cases r with
  | more l rest =>
    cases rest with
    | more r done => cases done; exact ⟨_,l,r⟩

private theorem pull (visible : Visible owns) (square : Squares step owns)
    {x z : X} {u : List E} (run : Run step x u z) (a : E)
    (first : ∀ i, owns i a → ∃ t, view owns i u = a :: t) :
    ∃ y w, step x a y ∧ Run step y w z ∧ Same owns u (a :: w) := by
  induction run with
  | empty x =>
    obtain ⟨i,hi⟩ := visible a
    obtain ⟨_,h⟩ := first i hi
    simp [view] at h
  | @more x y z b u edge tail ih =>
    by_cases same : b = a
    · subst b
      exact ⟨_,_,edge,tail,fun _ => rfl⟩
    have sep : Separate owns b a := by
      intro i hb
      cases ha : owns i a with
      | false => rfl
      | true =>
        obtain ⟨_,h⟩ := first i ha
        simp [view,hb] at h
        exact False.elim (same h.1)
    have rest : ∀ i, owns i a → ∃ t, view owns i u = a :: t := by
      intro i ha
      have hb : owns i b = false := by
        cases h : owns i b with
        | false => rfl
        | true => have := sep i h; simp [ha] at this
      simpa [view,hb] using first i ha
    obtain ⟨q,w,hit,done,eq⟩ := ih rest
    obtain ⟨t,left,right⟩ := square _ _ _ _ _ sep edge hit
    refine ⟨t,b::w,left,.more right done,?_⟩
    intro i
    have e := eq i
    cases hb : owns i b with
    | false => cases ha : owns i a <;> simpa [view,hb,ha] using e
    | true =>
      simp [view,sep i hb] at e
      simp [view,hb,sep i hb,e]

theorem global (visible : Visible owns) (h : Squares step owns) :
    Closed step owns := by
  intro x u v z eq run
  induction v generalizing x u with
  | nil =>
    cases run with
    | empty => exact .empty _
    | @more _ _ _ b _ _ _ =>
      obtain ⟨i,hi⟩ := visible b
      have := eq i
      simp [view,hi] at this
  | cons a v ih =>
    have first : ∀ i, owns i a → ∃ t, view owns i u = a :: t := by
      intro i hi
      exact ⟨view owns i v, by rw [eq i]; simp [view,hi]⟩
    obtain ⟨y,w,hit,done,permuted⟩ := pull step owns visible h run a first
    refine .more hit (ih y w ?_ done)
    intro i
    have e := (permuted i).symm.trans (eq i)
    cases hi : owns i a <;> simpa [view,hi] using e

theorem criterion (visible : Visible owns) :
    Closed step owns ↔ Squares step owns :=
  ⟨local_test step owns, global step owns visible⟩

#print axioms criterion
end Independence
