import Std

/- A single participant may select any legal reply. The environment
   resolves hidden alternatives after seeing that reply. -/
namespace Selection

structure Spec (X H E O D : Type) where
  start : H → X → Prop
  mode : X → D
  silent : X → X → Prop
  admitted : X → E → Prop
  allowed : X → E → O → Prop
  post : X → E → O → X → Prop
  writes : O → Prop

structure Table (S H E O D : Type) where
  enter : H → S
  mode : S → D
  emit : S → E → O
  update : S → E → S

variable {X H E O D S : Type} (p : Spec X H E O D)

/-- An admitted request must receive a permitted reply with a successor. -/
def legal (x : X) (e : E) (o : O) :=
  p.allowed x e o ∧ ∃ y, p.post x e o y

structure Match (m : Table S H E O D) (r : S → X → Prop) : Prop where
  entry : ∀ h x, p.start h x → r (m.enter h) x
  mode : ∀ s x, r s x → m.mode s = p.mode x
  silent : ∀ s x y, r s x → p.silent x y → r s y
  step : ∀ s x e, r s x → p.admitted x e →
    legal p x e (m.emit s e) ∧ ∀ y, p.post x e (m.emit s e) y →
      (p.writes (m.emit s e) → r (m.update s e) y) ∧
      (¬p.writes (m.emit s e) → r s y)

def realizable :=
  ∃ (S : Type) (m : Table S H E O D) (r : S → X → Prop), Match p m r

abbrev Block (X : Type) := X → Prop
abbrev Family (X : Type) := Block X → Prop

def covers (f : Family X) :=
  ∀ h, ∃ b : Subtype f, ∀ x, p.start h x → b.val x

/-- A single action must serve all members that admit the request.
    A refusal keeps the current block even if the world changes. -/
def advance (f : Family X) (b : Block X) :=
  (∃ d, ∀ x, b x → d = p.mode x) ∧
  (∀ x y, b x → p.silent x y → b y) ∧
  ∀ e, ∃ (o : O) (c : Subtype f), ∀ x, b x → p.admitted x e →
    legal p x e o ∧ ∀ y, p.post x e o y →
      (p.writes o → c.val y) ∧ (¬p.writes o → b y)

def viable (f : Family X) := ∀ b, f b → advance p f b

theorem criterion : realizable p ↔ ∃ f, viable p f ∧ covers p f := by
  constructor
  · rintro ⟨S,m,r,ok⟩
    let f : Family X := fun b => ∃ s, r s = b
    let row (s : S) : Subtype f := ⟨r s,s,rfl⟩
    refine ⟨f,?_,fun h => ⟨row (m.enter h),ok.entry h⟩⟩
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨m.mode s,ok.mode s⟩,ok.silent s,fun e =>
      ⟨m.emit s e,row (m.update s e),fun x => ok.step s x e⟩⟩
  · rintro ⟨f,good,init⟩
    let adm (s : Subtype f) := good s.val s.property
    let cell (s : Subtype f) (e : E) := (adm s).2.2 e
    let out s e := Classical.choose (cell s e)
    let dest s e := Classical.choose (Classical.choose_spec (cell s e))
    exact ⟨Subtype f,⟨fun h => Classical.choose (init h),
        fun s => Classical.choose (adm s).1,out,dest⟩,Subtype.val,
      fun h => Classical.choose_spec (init h),
      fun s => Classical.choose_spec (adm s).1,
      fun s => (adm s).2.1,
      fun s x e => Classical.choose_spec (Classical.choose_spec (cell s e)) x⟩

theorem monotone {f g : Family X} (inc : ∀ b, f b → g b) :
    ∀ b, advance p f b → advance p g b := by
  rintro b ⟨d,s,t⟩
  refine ⟨d,s,?_⟩
  intro e
  obtain ⟨o,c,w⟩ := t e
  exact ⟨o,⟨c.val,inc _ c.property⟩,w⟩

/-- Union of all postfixed families, independent of the entry signals. -/
def winning (b : Block X) := ∃ f, viable p f ∧ f b

theorem greatest {f : Family X} (v : viable p f) :
    ∀ b, f b → winning p b := fun _ h => ⟨f,v,h⟩

theorem postfixed : viable p (winning p) := by
  rintro b ⟨f,v,h⟩
  exact monotone p (greatest p v) b (v b h)

theorem fixed : advance p (winning p) = winning p := by
  apply funext
  intro b
  apply propext
  exact ⟨fun t => ⟨advance p (winning p),monotone p (postfixed p),t⟩,postfixed p b⟩

theorem test : realizable p ↔ covers p (winning p) := by
  rw [criterion]
  constructor
  · rintro ⟨f,v,init⟩ h
    obtain ⟨s,ok⟩ := init h
    exact ⟨⟨s.val,greatest p v _ s.property⟩,ok⟩
  · exact fun init => ⟨_,postfixed p,init⟩

/-- Delete blocks which cannot answer against the current family. -/
def members (xs : List (Block X)) : Family X := fun b => b ∈ xs

noncomputable def prune (xs : List (Block X)) : List (Block X) := by
  classical
  exact xs.filter (fun b => decide (advance p (members xs) b))

theorem survives (xs : List (Block X)) (b : Block X) :
    members (prune p xs) b ↔ members xs b ∧ advance p (members xs) b := by
  simp [members,prune]

noncomputable def iterate : Nat → List (Block X) → List (Block X)
  | 0, xs => xs
  | n+1, xs => iterate n (prune p xs)

theorem stable {xs : List (Block X)} (h : prune p xs = xs) (n : Nat) :
    iterate p n xs = xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,h,ih]

theorem converges (n : Nat) (xs : List (Block X)) (size : xs.length ≤ n) :
    viable p (members (iterate p n xs)) := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty,iterate,viable,members]
  | succ n ih =>
    by_cases h : prune p xs = xs
    · rw [stable p h]
      intro b mem
      exact ((survives p xs b).mp (h.symm ▸ mem : members (prune p xs) b)).2
    · have sub : (prune p xs).Sublist xs := List.filter_sublist
      have drop : (prune p xs).length < xs.length :=
        Nat.lt_of_not_ge (fun ge => h (sub.eq_of_length_le ge))
      exact ih (prune p xs) (by omega)

theorem retains (n : Nat) (xs : List (Block X))
    (inc : ∀ b, winning p b → members xs b) :
    ∀ b, winning p b → members (iterate p n xs) b := by
  induction n generalizing xs with
  | zero => exact inc
  | succ n ih => exact ih (prune p xs) (fun b h =>
      (survives p xs b).mpr ⟨inc b h,monotone p inc b (postfixed p b h)⟩)

/-- One deletion round per listed block suffices, even with duplicates. -/
theorem finite (xs : List (Block X)) (all : ∀ b, b ∈ xs) :
    members (iterate p xs.length xs) = winning p := by
  apply funext
  intro b
  exact propext ⟨greatest p (converges p _ xs (Nat.le_refl _)) b,
    retains p _ xs (fun c _ => all c) b⟩

#print axioms criterion
#print axioms fixed
#print axioms test
#print axioms finite
end Selection

/- Each eligible desk may send, but the pair must send exactly once. -/
namespace Desks

def allowed (a b u v : Bool) : Prop :=
  (u = true → a = true) ∧ (v = true → b = true) ∧ u ≠ v

-- For either projection, sending whenever eligible has a legal completion.
theorem projected (a b : Bool) (someDesk : a = true ∨ b = true) :
    (∃ v, allowed a b a v) ∧ (∃ u, allowed a b u b) := by
  refine ⟨⟨!a, ?_⟩, ⟨!b, ?_⟩⟩ <;> cases a <;> cases b <;> simp_all [allowed]

theorem impossible (f g : Bool → Bool) :
    ¬ ∀ a b, (a = true ∨ b = true) → allowed a b (f a) (g b) := by
  intro works
  obtain ⟨_, hb, ne₁⟩ := works true false (Or.inl rfl)
  obtain ⟨ha, _, ne₂⟩ := works false true (Or.inr rfl)
  obtain ⟨_, _, ne₃⟩ := works true true (Or.inl rfl)
  cases f0 : f false <;> cases g0 : g false <;>
    cases f1 : f true <;> cases g1 : g true <;> simp_all

#print axioms projected
#print axioms impossible
end Desks
