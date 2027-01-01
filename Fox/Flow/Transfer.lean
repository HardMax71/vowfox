import Fox.Flow.Host
import Fox.Flow.Assertion

namespace Fox.Flow

def reads (m : Model) (pop : Population) (stuck : Bool) : Observation → Bool
  | .deadlock => stuck && !pop.all m.finished
  | .finished none => pop.all m.finished
  | .finished (some k) => m.finished pop[k-1]!
  | .state k role tag => (pop[k-1]!.lookup role).get!.state.tag == tag

def observe (m : Model) (nodes : List Population) (g : CTL.Graph) : Assertion.Observe :=
  fun a i => reads m (nodes[i]?.getD #[]) (Graph.row g i).isEmpty a

namespace Host

-- Deadlock tests the unmodified relation. Only the path semantics stutter
-- at a sink, so a failed request never introduces an optional self-loop.
def Stuck (m : Model) (x : Population) := ¬ ∃ y, Step m x y

def Move (m : Model) (x y : Population) := Step m x y ∨ (Stuck m x ∧ y = x)

-- Only a stuck population can witness the second alternative by staying put.
theorem exists_move_iff {m : Model} {p : Population} {P : Population → Prop} :
    (∃ q, Move m p q ∧ P q) ↔ (∃ q, Step m p q ∧ P q) ∨ (Stuck m p ∧ P p) := by
  simp [Move,or_and_right,exists_or,and_assoc]

def Walk (m : Model) (x : Population) (p : Nat → Population) :=
  p 0 = x ∧ ∀ k, Move m (p k) (p (k+1))

def Over (m : Model) (all : Bool) (x : Population) (P : (Nat → Population) → Prop) :=
  if all then ∀ p, Walk m x p → P p else ∃ p, Walk m x p ∧ P p

def Atom (m : Model) (x : Population) : Observation → Prop
  | .deadlock => Stuck m x ∧ ¬x.all m.finished
  | a => reads m x false a

def Holds (m : Model) : Assertion → Population → Prop
  | .atom a, x => Atom m x a
  | .neg p, x => ¬ Holds m p x
  | .meet p q, x => Holds m p x ∧ Holds m q x
  | .join p q, x => Holds m p x ∨ Holds m q x
  | .implies p q, x => Holds m p x → Holds m q x
  | .next b p, x =>
    if b then ∀ y, Move m x y → Holds m p y else ∃ y, Move m x y ∧ Holds m p y
  | .untilOp b p q, x => Over m b x fun u =>
    ∃ k, Holds m q (u k) ∧ ∀ t < k, Holds m p (u t)
  | .eventually b p, x => Over m b x fun u => ∃ k, Holds m p (u k)
  | .always b p, x => Over m b x fun u => ∀ k, Holds m p (u k)

-- Dependent choice along one particular path. This construction also
-- works when two distinct graph indices denote the same population.
private theorem lift_walk {α β} {R : α → β → Prop} {A : α → α → Prop} {B : β → β → Prop}
    (lift : ∀ i x j, R i x → A i j → ∃ y, B x y ∧ R j y)
    {i x} (start : R i x) {u : Nat → α} (hu : u 0 = i ∧ ∀ k, A (u k) (u (k+1))) :
    ∃ v : Nat → β, (v 0 = x ∧ ∀ k, B (v k) (v (k+1))) ∧ ∀ k, R (u k) (v k) := by
  let next (k : Nat) (a : {x // R (u k) x}) :=
    lift (u k) a.val (u (k+1)) a.property (hu.2 k)
  let v : ∀ k, {x // R (u k) x} := Nat.rec (motive := fun k => {x // R (u k) x})
    ⟨x,by rwa [hu.1]⟩ (fun k a => ⟨(next k a).choose,(next k a).choose_spec.2⟩)
  exact ⟨fun k => (v k).val,⟨rfl,fun k => (next k (v k)).choose_spec.1⟩,fun k => (v k).property⟩

-- A graph node can stand for several populations. All populations in a
-- node must agree on observations and realize every outgoing edge.
structure Bisimulation (m : Model) (ns : List Population) (g : CTL.Graph)
    (R : Nat → Population → Prop) : Prop where
  view : ∀ {i x}, R i x → i < g.length ∧
    ∀ b a, reads m (ns[i]?.getD #[]) b a = reads m x b a
  lift : ∀ {i x j}, R i x → j ∈ Graph.row g i → ∃ y, Step m x y ∧ R j y
  project : ∀ {i x y}, R i x → Step m x y → ∃ j ∈ Graph.row g i, R j y

namespace Bisimulation
variable {m : Model} {ns : List Population} {g : CTL.Graph} {R : Nat → Population → Prop}

theorem stuck (h : Bisimulation m ns g R) {i x} (hx : R i x) :
    (Graph.row g i).isEmpty ↔ Stuck m x := by
  constructor
  · intro empty
    rintro ⟨y,step⟩
    obtain ⟨j,hj,_⟩ := h.project hx step
    simp [List.isEmpty_iff.mp empty] at hj
  · intro halt
    apply Classical.byContradiction
    intro active
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (Graph.row g i) (fun eq => active (by simp [eq]))
    obtain ⟨y,hy,_⟩ := h.lift hx hj
    exact halt ⟨y,hy⟩

private theorem next_row (g : CTL.Graph) (i : Nat) :
    CTL.succ g i = if (Graph.row g i).isEmpty then [i] else Graph.row g i := by
  unfold CTL.succ Graph.row
  cases g[i]? with
  | none => rfl
  | some xs => cases xs <;> rfl

theorem forward (h : Bisimulation m ns g R) (i x j) (hx : R i x) (hj : j ∈ CTL.succ g i) :
    ∃ y, Move m x y ∧ R j y := by
  rw [next_row] at hj
  split at hj
  · rename_i empty
    have := List.mem_singleton.mp hj
    subst j
    exact ⟨x,.inr ⟨(h.stuck hx).mp empty,rfl⟩,hx⟩
  · obtain ⟨y,step,rel⟩ := h.lift hx hj
    exact ⟨y,.inl step,rel⟩

theorem backward (h : Bisimulation m ns g R) (x i y) (hx : R i x) (step : Move m x y) :
    ∃ j ∈ CTL.succ g i, R j y := by
  rw [next_row]
  rcases step with real | ⟨halt,rfl⟩
  · rw [ite_eq_right (fun empty => (h.stuck hx).mp empty ⟨y,real⟩)]
    exact h.project hx real
  · exact ⟨i,by simp [(h.stuck hx).mpr halt],hx⟩

theorem paths (h : Bisimulation m ns g R) {i x} (hx : R i x)
    {P : (Nat → Nat) → Prop} {Q : (Nat → Population) → Prop}
    (agree : ∀ u v, (∀ k, R (u k) (v k)) → (P u ↔ Q v)) (b : Bool) :
    Assertion.Over g b i P ↔ Over m b x Q := by
  have fw : ∀ u, CTL.Walk g i u → ∃ v, Walk m x v ∧ (P u ↔ Q v) := by
    intro u hu
    obtain ⟨v,hv,rel⟩ := lift_walk (R := fun j y => R j y)
      (A := fun j k => k ∈ CTL.succ g j) (B := Move m) h.forward hx (u := u) hu
    exact ⟨v,hv,agree u v rel⟩
  have bw : ∀ v, Walk m x v → ∃ u, CTL.Walk g i u ∧ (P u ↔ Q v) := by
    intro v hv
    obtain ⟨u,hu,rel⟩ := lift_walk (R := fun y j => R j y)
      (A := Move m) (B := fun j k => k ∈ CTL.succ g j) h.backward hx (u := v) hv
    exact ⟨u,hu,agree u v rel⟩
  cases b <;> simp [Assertion.Over,Over] <;> grind

theorem transfer (h : Bisimulation m ns g R) (a : Assertion) {i x} (hx : R i x) :
    a.Holds g (observe m ns g) i ↔ Holds m a x := by
  induction a generalizing i x with
  | atom a =>
    obtain ⟨lt,view⟩ := h.view hx
    rw [Assertion.Holds,Holds,observe,view]
    cases a <;> simp [lt,Atom,reads,h.stuck hx]
    rename_i idx
    cases idx <;> rfl
  | neg a ih => exact not_congr (ih hx)
  | meet a b ih il => exact and_congr (ih hx) (il hx)
  | join a b ih il => exact or_congr (ih hx) (il hx)
  | implies a b ih il => exact imp_congr (ih hx) (il hx)
  | next b a ih =>
    cases b <;> simp only [Assertion.Holds,Holds,CTL.Next,Bool.false_eq_true,ite_false,ite_true]
    · constructor
      · rintro ⟨j,hj,hp⟩
        obtain ⟨y,hy,eq⟩ := h.forward _ _ _ hx hj
        exact ⟨y,hy,(ih eq).mp hp⟩
      · rintro ⟨y,hy,hp⟩
        obtain ⟨j,hj,eq⟩ := h.backward _ _ _ hx hy
        exact ⟨j,hj,(ih eq).mpr hp⟩
    · constructor
      · intro hp y hy
        obtain ⟨j,hj,eq⟩ := h.backward _ _ _ hx hy
        exact (ih eq).mp (hp j hj)
      · intro hp j hj
        obtain ⟨y,hy,eq⟩ := h.forward _ _ _ hx hj
        exact (ih eq).mpr (hp y hy)
  | untilOp b a z ih il =>
    rw [Assertion.Holds,Holds]
    apply h.paths hx (P := CTL.Visits (a.Holds g (observe m ns g)) (z.Holds g (observe m ns g)))
    intro u v rel
    exact exists_congr fun k => and_congr (il (rel k))
      (forall_congr' fun j => imp_congr Iff.rfl (ih (rel j)))
  | eventually b a ih =>
    rw [Assertion.Holds,Holds]
    exact h.paths hx (fun _ _ rel => exists_congr fun k => ih (rel k)) b
  | always b a ih =>
    rw [Assertion.Holds,Holds]
    exact h.paths hx (fun _ _ rel => forall_congr' fun k => ih (rel k)) b

end Bisimulation

theorem Exact.transfer {m n ns g} (h : Exact m n ns g) (a : Assertion) {i x}
    (hx : ns[i]? = some x) : a.Holds g (observe m ns g) i ↔ Holds m a x := by
  refine Bisimulation.transfer (R := fun j y => ns[j]? = some y) ?_ a hx
  constructor
  · intro j y hy
    exact ⟨h.size ▸ (List.getElem?_eq_some_iff.mp hy).choose, by simp [hy]⟩
  · intro j y k hy hk
    obtain ⟨closed,edges⟩ := h.edges j y hy
    have eq := List.getElem?_eq_getElem (closed k hk)
    exact ⟨_,(edges _).mpr ⟨k,hk,eq⟩,eq⟩
  · intro j y z hy hz
    exact ((h.edges j y hy).2 z).mp hz

end Host
end Fox.Flow
