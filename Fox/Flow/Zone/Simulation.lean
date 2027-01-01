import Fox.Flow.Zone.Projection

/- A projected trace may skip steps. Existential until only needs a
   finite prefix ending at a witness. Match its retained steps and
   discard the others, including repetitions at a sink. -/
namespace Fox.Flow.Zone.Cutoff

structure Simulation (m : Model) (R : Population → Population → Prop) : Prop where
  advance : ∀ {p q y}, R p q → Host.Move m p y → ∃ z, (z = q ∨ Host.Step m q z) ∧ R y z

variable {m : Model} {n k : Nat} {xs : List Nat} {f : Nat → Nat}
  {R : Population → Population → Prop} {p q : Population}

def Related (m : Model) (n k : Nat) (xs : List Nat) (f : Nat → Nat) (p q : Population) :=
  Host.Reachable m n p ∧ Host.Reachable m k q ∧ View m xs f p q

-- Projection leaves every slot outside the selected image unchanged.
theorem framed (saved : Nat → Case) :
    Simulation m (fun p q => Related m n k xs f p q ∧ Outside (xs.map f) saved q) where
  advance := by
    rintro p q y ⟨⟨hp,hq,v⟩,rest⟩ (step|⟨_,rfl⟩)
    · obtain ⟨z,edge,w,keep⟩ := v.advance hp hq step
      have hz : Host.Reachable m k z := edge.elim (fun eq => eq.symm ▸ hq) hq.next
      exact ⟨z,edge,⟨hp.next step,hz,w⟩,keep saved rest⟩
    exact ⟨q,.inl rfl,⟨hp,hq,v⟩,rest⟩

theorem simulation : Simulation m (Related m n k xs f) where
  advance := by
    intro p q y rel move
    obtain ⟨z,edge,w,_⟩ := (framed (fun j => q[j]!)).advance ⟨rel,fun _ _ _ => rfl⟩ move
    exact ⟨z,edge,w⟩

def Preserves (R : Population → Population → Prop) (P Q : Population → Prop) :=
  ∀ ⦃p q⦄, R p q → P p → Q q

theorem Simulation.until {P Q P' Q' : Population → Prop} (sim : Simulation m R)
    (a : Preserves R P P') (b : Preserves R Q Q') :
    Preserves R (Solver.Until m false P Q) (Solver.Until m false P' Q') := by
  rintro p q r ⟨w,walk,d,goal,prior⟩
  induction d generalizing p q w with
  | zero => exact Solver.now (b r (walk.1 ▸ goal))
  | succ d ih =>
    have step : Host.Move m p (w 1) := walk.1 ▸ walk.2 0
    obtain ⟨z,edge,rel⟩ := sim.advance r step
    have tail := ih rel (fun i => w (i+1)) ⟨rfl,fun i => walk.2 (i+1)⟩ goal
      (fun i hi => prior (i+1) (by omega))
    rcases edge with rfl|h
    · exact tail
    exact Solver.later (a r (walk.1 ▸ prior 0 (by omega))) ⟨_,.inl h,tail⟩

-- A polarity tracks whether projection must preserve truth or falsity.
-- Under negation the obligation flips, including the premise of implies.
def signed (pos : Bool) (m : Model) (a : Assertion) (p : Population) :=
  if pos then Host.Holds m a p else ¬Host.Holds m a p

def fragment (rename : Nat → Option Nat) (pos : Bool) : Assertion → Option Assertion
  | .atom (.state i role tag) => (rename i).map fun j => .atom (.state j role tag)
  | .atom (.finished (some i)) => (rename i).map fun j => .atom (.finished (some j))
  | .neg a => return .neg (← fragment rename (!pos) a)
  | .meet a b => return .meet (← fragment rename pos a) (← fragment rename pos b)
  | .join a b => return .join (← fragment rename pos a) (← fragment rename pos b)
  | .implies a b => return .implies (← fragment rename (!pos) a) (← fragment rename pos b)
  | .eventually false a => if pos then (fragment rename true a).map (.eventually false) else none
  | .always true a => if pos then none else (fragment rename false a).map (.always true)
  | .untilOp false a b => if pos then do
      return .untilOp false (← fragment rename true a) (← fragment rename true b)
    else none
  | _ => none

variable {rename undo : Nat → Option Nat}

theorem fragment_sound {a b : Assertion} {pos : Bool} (sim : Simulation m R)
    (same : ∀ ⦃p q⦄, R p q → ∀ i j, rename i = some j → p[i-1]! = q[j-1]!)
    (eq : fragment rename pos a = some b) :
    Preserves R (signed pos m a) (signed pos m b) := by
  induction a generalizing b pos with
  | atom o =>
    intro p q rel
    cases o with
    | deadlock => contradiction
    | finished i =>
      cases i with
      | none => contradiction
      | some i =>
        simp [fragment] at eq
        obtain ⟨_,h,rfl⟩ := eq
        simp [signed,Host.Holds,Host.Atom,reads,same rel _ _ h]
    | state i role tag =>
      simp [fragment] at eq
      obtain ⟨_,h,rfl⟩ := eq
      simp [signed,Host.Holds,Host.Atom,reads,same rel _ _ h]
  | neg a ih =>
    simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    intro p q r
    have h := ih ha r
    cases pos <;> simp [signed,Host.Holds] at h ⊢ <;> grind
  | meet a b ih il | join a b ih il | implies a b ih il =>
    simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    intro p q r
    have h := ih ha r
    have g := il hb r
    cases pos <;> simp [signed,Host.Holds] at h g ⊢ <;> grind
  | eventually all a ih =>
    cases all <;> cases pos <;> simp [fragment] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simpa [Preserves,signed,Host.Holds,Solver.Until] using
      sim.until (P := fun _ => True) (P' := fun _ => True) (fun _ _ _ _ => trivial) (ih ha)
  | always all a ih =>
    cases all <;> cases pos <;> simp [fragment] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simpa [Preserves,signed,Host.Holds,Solver.Until,Host.Over] using
      sim.until (P := fun _ => True) (P' := fun _ => True) (fun _ _ _ _ => trivial) (ih ha)
  | untilOp all a b ih il =>
    cases all <;> cases pos <;> simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    exact sim.until (ih ha) (il hb)
  | next => contradiction

theorem fragment_inverse {a b : Assertion} {pos : Bool}
    (inv : ∀ i j, rename i = some j → undo j = some i) (eq : fragment rename pos a = some b) :
    fragment undo pos b = some a := by
  induction a generalizing b pos with
  | atom o =>
    cases o with
    | deadlock => contradiction
    | finished i =>
      cases i with
      | none => contradiction
      | some i =>
        simp [fragment] at eq
        obtain ⟨_,h,rfl⟩ := eq
        simp [fragment,inv _ _ h]
    | state i role tag =>
      simp [fragment] at eq
      obtain ⟨_,h,rfl⟩ := eq
      simp [fragment,inv _ _ h]
  | neg a ih =>
    simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simp [fragment,ih ha]
  | meet a b ih il | join a b ih il | implies a b ih il =>
    simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    simp [fragment,ih ha,il hb]
  | eventually all a ih | always all a ih =>
    cases all <;> cases pos <;> simp [fragment] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simp [fragment,ih ha]
  | untilOp all a b ih il =>
    cases all <;> cases pos <;> simp [fragment,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    simp [fragment,ih ha,il hb]
  | next => contradiction

end Fox.Flow.Zone.Cutoff
