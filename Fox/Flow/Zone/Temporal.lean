import Fox.Flow.Transfer

/- Symbolic CTL for independent clocks. The solver needs no bound on
   the number of concrete states. A resource limit can only return none.
   Soundness requires a representation theorem for the supplied operations. -/
namespace Fox.Flow.Zone
open Host

structure Solver (α : Type) where
  full : α
  atom : Observation → α
  neg : α → α
  meet : α → α → α
  join : α → α → α
  step : Bool → α → α
  subset : α → α → Bool
  fits : α → Bool

namespace Solver
variable {α : Type}

def iterate (s : Solver α) (all : Bool) (p x : α) : Nat → Option α
  | 0 => none
  | fuel+1 =>
    let more := s.meet p (s.step all x)
    if s.subset more x then some x else
    let larger := s.join x more
    if s.fits larger then iterate s all p larger fuel else none

def eval (s : Solver α) (fuel : Nat) : Assertion → Option α
  | .atom a => some (s.atom a)
  | .neg a => return s.neg (← s.eval fuel a)
  | .meet a b => return s.meet (← s.eval fuel a) (← s.eval fuel b)
  | .join a b => return s.join (← s.eval fuel a) (← s.eval fuel b)
  | .implies a b => return s.join (s.neg (← s.eval fuel a)) (← s.eval fuel b)
  | .next all a => return s.step all (← s.eval fuel a)
  | .untilOp all p q => do s.iterate all (← s.eval fuel p) (← s.eval fuel q) fuel
  | .eventually all a => do s.iterate all s.full (← s.eval fuel a) fuel
  | .always all a => return s.neg (← s.iterate (!all) s.full (s.neg (← s.eval fuel a)) fuel)

def Next (m : Model) (all : Bool) (P : Population → Prop) (x : Population) :=
  if all then ∀ y, Move m x y → P y else ∃ y, Move m x y ∧ P y

def Until (m : Model) (all : Bool) (P Q : Population → Prop) (x : Population) :=
  Over m all x fun u => ∃ k, Q (u k) ∧ ∀ t < k, P (u t)

structure Sound (s : Solver α) (m : Model) (n : Nat) (mem : α → Population → Prop) : Prop where
  full : ∀ x, Host.Reachable m n x → mem s.full x
  atom : ∀ x, Host.Reachable m n x → ∀ a, mem (s.atom a) x ↔ Atom m x a
  neg : ∀ x, Host.Reachable m n x → ∀ a, mem (s.neg a) x ↔ ¬mem a x
  meet : ∀ x, Host.Reachable m n x → ∀ a b, mem (s.meet a b) x ↔ mem a x ∧ mem b x
  join : ∀ x, Host.Reachable m n x → ∀ a b, mem (s.join a b) x ↔ mem a x ∨ mem b x
  step : ∀ x, Host.Reachable m n x → ∀ all a, (mem (s.step all a) x ↔ Next m all (mem a) x)
  subset : ∀ a b, s.subset a b → ∀ x, Host.Reachable m n x → mem a x → mem b x

variable {m : Model} {n : Nat} {s : Solver α} {mem : α → Population → Prop}
  {x y : Population} {P Q : Population → Prop} {b : Bool}

theorem reach (hx : Host.Reachable m n x) (h : Move m x y) : Host.Reachable m n y := by
  rcases h with step | ⟨_,rfl⟩
  · exact hx.next step
  · exact hx

private theorem live (m : Model) (x : Population) : ∃ y, Move m x y := by
  by_cases h : Stuck m x
  · exact ⟨x,.inr ⟨h,rfl⟩⟩
  · obtain ⟨y,h⟩ := Classical.byContradiction (fun h' : Stuck m x => h h')
    exact ⟨y,.inl h⟩

theorem now (h : Q x) : Until m b P Q x := by
  cases b
  · let step (v : Population) := (live m v).choose
    let u : Nat → Population := Nat.rec (motive := fun _ => Population) x (fun _ v => step v)
    exact ⟨u,⟨rfl,fun k => (live m (u k)).choose_spec⟩,0,h,by simp⟩
  · intro u hu
    exact ⟨0,hu.1.symm ▸ h,by simp⟩

theorem later (hp : P x) (h : Next m b (Until m b P Q) x) :
    Until m b P Q x := by
  have shift (u : Nat → Population) (start : u 0 = x)
      (visits : ∃ k, Q (u (k+1)) ∧ ∀ j < k, P (u (j+1))) :
      ∃ k, Q (u k) ∧ ∀ j < k, P (u j) := by
    obtain ⟨k,hq,prior⟩ := visits
    refine ⟨k+1,hq,?_⟩
    intro j hj
    cases j with
    | zero => exact start.symm ▸ hp
    | succ j => exact prior j (by omega)
  cases b
  · obtain ⟨y,edge,u,walk,visits⟩ := h
    let v : Nat → Population := fun k => match k with | 0 => x | i+1 => u i
    refine ⟨v,⟨rfl,?_⟩,shift v rfl visits⟩
    intro k
    cases k with
    | zero => exact (show Move m x (u 0) by rwa [walk.1])
    | succ k => exact walk.2 k
  · intro u hu
    apply shift u hu.1
    exact h (u 1) (hu.1 ▸ hu.2 0) (fun k => u (k+1)) ⟨rfl,fun k => hu.2 (k+1)⟩

-- A closed set containing Q includes every state satisfying strong until.
-- For universal until, staying outside it constructs a counterexample path.
private theorem least {X : Population → Prop}
    (base : ∀ v, Host.Reachable m n v → Q v → X v)
    (closed : ∀ v, Host.Reachable m n v → P v → Next m b X v → X v)
    (hx : Host.Reachable m n x) (u : Until m b P Q x) : X x := by
  cases b
  · obtain ⟨w,hw,k,hq,prior⟩ := u
    induction k generalizing x w with
    | zero => exact base _ hx (hw.1 ▸ hq)
    | succ k ih =>
      have edge : Move m x (w 1) := hw.1 ▸ hw.2 0
      refine closed _ hx (hw.1 ▸ prior 0 (by omega)) ⟨w 1,edge,?_⟩
      exact ih (reach hx edge) (fun i => w (i+1)) ⟨rfl,fun i => hw.2 (i+1)⟩ hq
        (fun i hi => prior (i+1) (by omega))
  · apply Classical.byContradiction
    intro start
    have choose (v) : ∃ w, Move m v w ∧
        (Host.Reachable m n v → ¬ X v → P v → ¬ X w) := by
      by_cases active : Host.Reachable m n v ∧ ¬ X v ∧ P v
      · apply Classical.byContradiction
        intro bad
        exact active.2.1 (closed v active.1 active.2.2 fun w edge =>
          Classical.byContradiction fun no => bad ⟨w,edge,fun _ _ _ => no⟩)
      · obtain ⟨w,edge⟩ := live m v
        exact ⟨w,edge,fun hr h hp => (active ⟨hr,h,hp⟩).elim⟩
    let w : Nat → Population := Nat.rec (motive := fun _ => Population) x (fun _ v => (choose v).choose)
    obtain ⟨k,hq,prior⟩ := u w ⟨rfl,fun i => (choose (w i)).choose_spec.1⟩
    have outside (i) (hi : i ≤ k) : Host.Reachable m n (w i) ∧ ¬X (w i) := by
      induction i with
      | zero => exact ⟨hx,start⟩
      | succ i ih =>
        obtain ⟨hr,no⟩ := ih (by omega)
        have spec := (choose (w i)).choose_spec
        exact ⟨reach hr spec.1,spec.2 hr no (prior i (by omega))⟩
    obtain ⟨hr,no⟩ := outside k (Nat.le_refl _)
    exact no (base _ hr hq)

private theorem next_mono (hx : Host.Reachable m n x)
    (imp : ∀ y, Host.Reachable m n y → P y → Q y) (h : Next m b P x) : Next m b Q x := by
  cases b
  · obtain ⟨y,e,hp⟩ := h
    exact ⟨y,e,imp y (reach hx e) hp⟩
  · exact fun y e => imp y (reach hx e) (h y e)

def Represents (m : Model) (n : Nat) (mem : α → Population → Prop) (a : α)
    (p : Population → Prop) := ∀ v, Host.Reachable m n v → (mem a v ↔ p v)

-- A set can represent a property at several different orderings of the
-- same population. Fixed points need only preserve that correspondence.
abbrev Predicate := Population → Prop

structure Logic (s : Solver α) (m : Model) (n : Nat) (rep : α → Predicate → Prop) : Prop where
  congr : ∀ {a P Q}, rep a P → (∀ v, Host.Reachable m n v → (P v ↔ Q v)) → rep a Q
  full : rep s.full (fun _ => True)
  neg : ∀ {a P}, rep a P → rep (s.neg a) (fun v => ¬P v)
  meet : ∀ {a b P Q}, rep a P → rep b Q → rep (s.meet a b) (fun v => P v ∧ Q v)
  join : ∀ {a b P Q}, rep a P → rep b Q → rep (s.join a b) (fun v => P v ∨ Q v)
  step : ∀ b {a P}, rep a P → rep (s.step b a) (Next m b P)
  subset : ∀ {a b P Q}, rep a P → rep b Q → s.subset a b →
    ∀ v, Host.Reachable m n v → P v → Q v

theorem Sound.logic (h : Sound s m n mem) : Logic s m n (Represents m n mem) where
  congr := fun ha eq v hv => (ha v hv).trans (eq v hv)
  full := fun v hv => iff_true_intro (h.full v hv)
  neg := fun ha v hv => (h.neg v hv _).trans (not_congr (ha v hv))
  meet := fun ha hb v hv => (h.meet v hv _ _).trans (and_congr (ha v hv) (hb v hv))
  join := fun ha hb v hv => (h.join v hv _ _).trans (or_congr (ha v hv) (hb v hv))
  step := by
    intro b a P ha v hv
    rw [h.step v hv b a]
    exact ⟨next_mono hv (fun u hu => (ha u hu).mp),next_mono hv (fun u hu => (ha u hu).mpr)⟩
  subset := fun ha hb sub v hv pv => (hb v hv).mp (h.subset _ _ sub v hv ((ha v hv).mpr pv))

variable {rep : α → Predicate → Prop}

theorem Logic.until_correct (h : Logic s m n rep) {p q out : α} {fuel : Nat}
    (hp : rep p P) (hq : rep q Q) (ok : s.iterate b p q fuel = some out) :
    rep out (Until m b P Q) := by
  suffices ∀ fuel a (X : Predicate), rep a X →
      (∀ v, Host.Reachable m n v → Q v → X v) →
      (∀ v, Host.Reachable m n v → X v → Until m b P Q v) →
      s.iterate b p a fuel = some out → rep out (Until m b P Q) from
    this fuel q Q hq (fun _ _ => id) (fun _ _ v => now v) ok
  intro k
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    intro a X ha base safe result
    have more := h.meet hp (h.step b ha)
    rw [iterate] at result
    split at result
    · rename_i sub
      cases result
      apply h.congr ha
      intro v hv
      exact ⟨safe v hv, least base (fun u hu hP hn => h.subset more ha sub u hu ⟨hP,hn⟩) hv⟩
    dsimp only at result
    split at result
    · apply ih _ _ (h.join ha more) _ _ result
      · exact fun v hv hq => .inl (base v hv hq)
      · rintro v hv (hit|⟨left,right⟩)
        · exact safe v hv hit
        exact later left (next_mono hv safe right)
    · contradiction

theorem Sound.until_correct (h : Sound s m n mem) {p q out : α} {fuel : Nat}
    (hp : Represents m n mem p P) (hq : Represents m n mem q Q)
    (ok : s.iterate b p q fuel = some out) :
    Represents m n mem out (Until m b P Q) := h.logic.until_correct hp hq ok

def observations : Assertion → List Observation
  | .atom a => [a]
  | .neg a | .next _ a | .eventually _ a | .always _ a => observations a
  | .meet a b | .join a b | .implies a b | .untilOp _ a b => observations a ++ observations b

theorem Logic.eval_correct (h : Logic s m n rep) (a : Assertion) {fuel : Nat} {out : α}
    (atoms : ∀ o ∈ observations a, rep (s.atom o) (fun p => Atom m p o))
    (ok : s.eval fuel a = some out) : rep out (Host.Holds m a) := by
  induction a generalizing out with
  | atom a =>
    simp only [eval, Option.some.injEq] at ok
    subst out
    exact h.congr (atoms a (by simp [observations])) fun _ _ => by rw [Host.Holds]
  | neg a ih =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,rfl⟩ := ok
    exact h.congr (h.neg (ih atoms hp)) fun _ _ => by rw [Host.Holds]
  | meet a b ih il =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,q,hq,rfl⟩ := ok
    simp only [observations,List.forall_mem_append] at atoms
    exact h.congr (h.meet (ih atoms.1 hp) (il atoms.2 hq)) fun _ _ => by rw [Host.Holds]
  | join a b ih il =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,q,hq,rfl⟩ := ok
    simp only [observations,List.forall_mem_append] at atoms
    exact h.congr (h.join (ih atoms.1 hp) (il atoms.2 hq)) fun _ _ => by rw [Host.Holds]
  | implies a b ih il =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,q,hq,rfl⟩ := ok
    simp only [observations,List.forall_mem_append] at atoms
    apply h.congr (h.join (h.neg (ih atoms.1 hp)) (il atoms.2 hq))
    intro v _
    simp [Host.Holds,Classical.or_iff_not_imp_left]
  | next b a ih =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,rfl⟩ := ok
    exact h.congr (h.step b (ih atoms hp)) fun _ _ => by rw [Host.Holds]; rfl
  | untilOp b a z ih il =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,q,hq,eq⟩ := ok
    simp only [observations,List.forall_mem_append] at atoms
    exact h.congr (h.until_correct (ih atoms.1 hp) (il atoms.2 hq) eq)
      fun _ _ => by rw [Host.Holds]; rfl
  | eventually b a ih =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,eq⟩ := ok
    exact h.congr (h.until_correct h.full (ih atoms hp) eq) fun _ _ => by simp [Until,Host.Holds]
  | always b a ih =>
    simp [eval, Option.bind_eq_some_iff] at ok
    obtain ⟨p,hp,q,eq,rfl⟩ := ok
    apply h.congr (h.neg (h.until_correct h.full (h.neg (ih atoms hp)) eq))
    intro v _
    cases b <;> simp [Until,Host.Holds,Over,Classical.not_forall]

theorem Sound.eval_correct (h : Sound s m n mem) (a : Assertion) {fuel : Nat} {out : α}
    (ok : s.eval fuel a = some out) : Represents m n mem out (Host.Holds m a) :=
  h.logic.eval_correct a (fun o _ v hv => h.atom v hv o) ok

end Solver
end Fox.Flow.Zone
