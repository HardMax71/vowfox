import Observation

/- A fixed environment owns the raw attempts, routing, and choice of
   successor. It can react to the joint response. A hidden branch or
   caller choice is retained in the world or attempt throughout. -/
namespace Composition
open Observation

structure Arena (X U A I H E O D : Type) where
  start : U → X → Prop
  signal : I → U → H
  readout : I → X → D
  input : I → X → A → Option E
  trial : X → A → Prop
  desired : I → X → A → O
  post : X → A → (I → Option O) → X → Prop
  writes : I → O → Prop

variable {X U A I H E O D : Type} (p : Arena X U A I H E O D)

def reference (x : X) (a : A) (i : I) : Option O :=
  (p.input i x a).map fun _ => p.desired i x a

def source (x : X) (a : A) (y : X) :=
  p.trial x a ∧ p.post x a (reference p x a) y

/-- Without this premise an attempted input with no successor contributes
    no projected edge. Refusals must also have a modeled successor. -/
def Productive := ∀ x a, p.trial x a → ∃ y, p.post x a (reference p x a) y

/-- Inactive sites observe no request, even when other sites act.
    Each projection is computed from all reference edges. -/
def project (i : I) : Spec X H E O D where
  start h x := ∃ u, p.signal i u = h ∧ p.start u x
  mode := p.readout i
  silent x y := ∃ a, source p x a y ∧ p.input i x a = none
  step x e o y := ∃ a, source p x a y ∧ p.input i x a = some e ∧ p.desired i x a = o
  writes := p.writes i

abbrev Memory (S : I → Type) := (i : I) → S i
variable {S : I → Type} (m : (i : I) → Table (S i) H E O D)

def boot (u : U) : Memory S := fun i => (m i).enter (p.signal i u)

def response (s : Memory S) (x : X) (a : A) (i : I) : Option O :=
  (p.input i x a).map ((m i).emit (s i))

def display (s : Memory S) (i : I) := (m i).mode (s i)

/-- The implementation consults its own output when deciding whether
    to write. Classical decidability is used only for the abstract policy. -/
noncomputable def advance (s : Memory S) (x : X) (a : A) : Memory S := by
  classical
  exact fun i => match p.input i x a with
    | none => s i
    | some e => if p.writes i ((m i).emit (s i) e) then (m i).update (s i) e else s i

def candidate (s : Memory S) (x : X) (a : A) (y : X) (t : Memory S) :=
  p.trial x a ∧ p.post x a (response p m s x a) y ∧ t = advance p m s x a

def related (r : ∀ i, S i → X → Prop) (s : Memory S) (x : X) := ∀ i, r i (s i) x

/-- The same world is retained on both sides. At a related pair the two
    environments have exactly the same successors for each raw attempt. -/
structure Bisim (R : Memory S → X → Prop) : Prop where
  entry : ∀ u x, p.start u x → R (boot p m u) x
  mode : ∀ s x, R s x → display m s = fun i => p.readout i x
  reply : ∀ s x a, R s x → p.trial x a → response p m s x a = reference p x a
  branches : ∀ s x a y, R s x → p.trial x a →
    (p.post x a (response p m s x a) y ↔ p.post x a (reference p x a) y)
  preserve : ∀ s x a y, R s x → source p x a y → R (advance p m s x a) y

variable {p m} {R : Memory S → X → Prop} {r : ∀ i, S i → X → Prop}

theorem compose (total : Productive p) (ok : ∀ i, Match (project p i) (m i) (r i)) :
    Bisim p m (related r) := by
  have reply : ∀ s x a, related r s x → p.trial x a →
      response p m s x a = reference p x a := by
    intro s x a rel trial
    obtain ⟨y,post⟩ := total x a trial
    funext i
    unfold response reference
    cases h : p.input i x a with
    | none => rfl
    | some e =>
      have step : (project p i).step x e (p.desired i x a) y :=
        ⟨a,⟨trial,post⟩,h,rfl⟩
      exact congrArg some ((ok i).step _ _ _ _ _ (rel i) step).1
  constructor
  · intro u x init i
    exact (ok i).entry _ _ ⟨u,rfl,init⟩
  · intro s x rel
    funext i
    exact (ok i).mode _ _ (rel i)
  · exact reply
  · intro s x a y rel trial
    rw [reply s x a rel trial]
  · intro s x a y rel move i
    cases h : p.input i x a with
    | none =>
      have silent : (project p i).silent x y := ⟨a,move,h⟩
      simpa only [advance,h] using (ok i).silent _ _ _ (rel i) silent
    | some e =>
      have step : (project p i).step x e (p.desired i x a) y := ⟨a,move,h,rfl⟩
      obtain ⟨same,write,fixed⟩ := (ok i).step _ _ _ _ _ (rel i) step
      simp only [advance,h]
      split
      · apply write
        rw [← same]
        assumption
      · apply fixed
        rw [← same]
        assumption

theorem Bisim.forward (b : Bisim p m R) {s x a y}
    (rel : R s x) (move : source p x a y) :
    ∃ t, candidate p m s x a y t ∧ R t y :=
  ⟨_,⟨move.1,(b.branches s x a y rel move.1).mpr move.2,rfl⟩,
    b.preserve s x a y rel move⟩

theorem Bisim.backward (b : Bisim p m R) {s x a y t}
    (rel : R s x) (move : candidate p m s x a y t) :
    source p x a y ∧ R t y := by
  obtain ⟨trial,post,rfl⟩ := move
  have step : source p x a y := ⟨trial,(b.branches s x a y rel trial).mp post⟩
  exact ⟨step,b.preserve s x a y rel step⟩

/-- Infinite runs retain the same world path, raw attempts, public modes
    and complete feedback vectors. No fairness premise is inferred. -/
theorem Bisim.runs (b : Bisim p m R) (u : U) (x : Nat → X) (a : Nat → A)
    (d : Nat → I → D) (o : Nat → I → Option O) :
    (p.start u (x 0) ∧ ∀ n, source p (x n) (a n) (x (n+1)) ∧
        d n = (fun i => p.readout i (x n)) ∧ o n = reference p (x n) (a n)) ↔
    (p.start u (x 0) ∧ ∃ s : Nat → Memory S, s 0 = boot p m u ∧
      ∀ n, candidate p m (s n) (x n) (a n) (x (n+1)) (s (n+1)) ∧
        d n = display m (s n) ∧ o n = response p m (s n) (x n) (a n)) := by
  constructor
  · rintro ⟨start,run⟩
    let s : Nat → Memory S := Nat.rec (boot p m u) fun n t => advance p m t (x n) (a n)
    have rel (n : Nat) : R (s n) (x n) := by
      induction n with
      | zero => exact b.entry u _ start
      | succ n ih => exact b.preserve _ _ _ _ ih (run n).1
    refine ⟨start,s,rfl,?_⟩
    intro n
    obtain ⟨step,mode,reply⟩ := run n
    exact ⟨⟨step.1,(b.branches _ _ _ _ (rel n) step.1).mpr step.2,rfl⟩,
      mode.trans (b.mode _ _ (rel n)).symm,
      reply.trans (b.reply _ _ _ (rel n) step.1).symm⟩
  · rintro ⟨start,s,first,run⟩
    have rel (n : Nat) : R (s n) (x n) := by
      induction n with
      | zero => rw [first]; exact b.entry u _ start
      | succ n ih => exact (b.backward ih (run n).1).2
    refine ⟨start,?_⟩
    intro n
    obtain ⟨step,mode,reply⟩ := run n
    exact ⟨(b.backward (rel n) step).1,mode.trans (b.mode _ _ (rel n)),
      reply.trans (b.reply _ _ _ (rel n) step.1)⟩

#print axioms compose
#print axioms Bisim.forward
#print axioms Bisim.backward
#print axioms Bisim.runs
end Composition
