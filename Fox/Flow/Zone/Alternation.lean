import Fox.Flow.Zone.Simulation
import Fox.Flow.Zone.Blockers

/- In an untimed independent flow every omitted case is neutral in
   every state. We can reverse the simulation at an intermediate state
   and continue a path there. This permits alternation of EF and AG. -/
namespace Fox.Flow.Zone.Cutoff
open Independent

variable {m : Model} {xs : List Nat} {n k : Nat} {R : Population → Population → Prop}

def separate (m : Model) := m.capacities.isEmpty && !mayExpire m

private theorem neutral (sep : separate m) (c : Case) : Neutral m c := by
  obtain ⟨empty,quiet⟩ := Bool.and_eq_true_iff.mp sep
  exact ⟨untimed (by simpa using quiet) c,by simp [List.isEmpty_iff.mp empty]⟩

private theorem reverse_view (sep : separate m)
    (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k) :
    Simulation m (fun q p => Related m n k xs xs.idxOf p q) where
  advance := by
    rintro q p y ⟨hp,hq,v⟩ (step|⟨_,rfl⟩)
    · have free : idle m := by simp [idle,List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp sep).1]
      have size := (invariant free hp).1
      have len := (invariant free hq).1
      have rev : View m (xs.map xs.idxOf) (fun j => xs[j]!) q p := by
        refine ⟨by rw [size,len]; exact expand h bounds fits,?_,fun _ _ _ => neutral sep _⟩
        intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        rw [lookup hi,v.same _ hi]
      obtain ⟨z,edge,w⟩ := rev.advance hq hp step
      have next : Host.Reachable m n z := by
        rcases edge with rfl|e
        · exact hp
        exact hp.next e
      refine ⟨z,edge,next,hq.next step,?_,?_,fun _ _ _ => neutral sep _⟩
      · rw [(invariant free next).1,(invariant free (hq.next step)).1]
        exact compact h bounds fits
      intro i hi
      have e := w.same (xs.idxOf i) (List.mem_map_of_mem hi)
      rwa [lookup hi,eq_comm] at e
    exact ⟨_,.inl rfl,hp,hq,v⟩

def alternate (rename : Nat → Option Nat) : Assertion → Option Assertion
  | .atom o => fragment rename true (.atom o)
  | .neg a => return .neg (← alternate rename a)
  | .meet a b => return .meet (← alternate rename a) (← alternate rename b)
  | .join a b => return .join (← alternate rename a) (← alternate rename b)
  | .implies a b => return .implies (← alternate rename a) (← alternate rename b)
  | .eventually false a => (alternate rename a).map (.eventually false)
  | .always true a => (alternate rename a).map (.always true)
  | .untilOp false a b => return .untilOp false (← alternate rename a) (← alternate rename b)
  | _ => none

private def Agree (R : Population → Population → Prop) (P Q : Population → Prop) :=
  ∀ ⦃p q⦄, R p q → (P p ↔ Q q)

private theorem until_agree {P Q P' Q' : Population → Prop}
    (fwd : Simulation m R) (back : Simulation m (fun q p => R p q))
    (a : Agree R P P') (b : Agree R Q Q') :
    Agree R (Solver.Until m false P Q) (Solver.Until m false P' Q') := by
  intro p q rel
  exact ⟨fwd.until (fun _ _ h => (a h).mp) (fun _ _ h => (b h).mp) rel,
    back.until (fun _ _ h => (a h).mpr) (fun _ _ h => (b h).mpr) rel⟩

private theorem agree {a b : Assertion} {rename : Nat → Option Nat}
    (fwd : Simulation m R) (back : Simulation m (fun q p => R p q))
    (same : ∀ ⦃p q⦄, R p q → ∀ i j, rename i = some j → p[i-1]! = q[j-1]!)
    (eq : alternate rename a = some b) :
    Agree R (Host.Holds m a) (Host.Holds m b) := by
  have triv : Agree R (fun _ => True) (fun _ => True) := fun _ _ _ => Iff.rfl
  induction a generalizing b with
  | atom o =>
    intro p q rel
    cases o with
    | deadlock => contradiction
    | finished i =>
      cases i with
      | none => contradiction
      | some i =>
        simp [alternate,fragment] at eq
        obtain ⟨_,h,rfl⟩ := eq
        simp [Host.Holds,Host.Atom,reads,same rel _ _ h]
    | state i role tag =>
      simp [alternate,fragment] at eq
      obtain ⟨_,h,rfl⟩ := eq
      simp [Host.Holds,Host.Atom,reads,same rel _ _ h]
  | neg a ih =>
    simp [alternate,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    intro p q r
    simp [Host.Holds,ih ha r]
  | meet a b ih il | join a b ih il | implies a b ih il =>
    simp [alternate,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    intro p q r
    simp [Host.Holds,ih ha r,il hb r]
  | eventually all a ih =>
    cases all <;> simp [alternate] at eq
    obtain ⟨_,ha,rfl⟩ := eq
    simpa [Agree,Solver.Until,Host.Holds] using until_agree fwd back triv (ih ha)
  | always all a ih =>
    cases all <;> simp [alternate] at eq
    obtain ⟨x,ha,rfl⟩ := eq
    have neg : Agree R (fun p => ¬Host.Holds m a p) (fun q => ¬Host.Holds m x q) :=
      fun _ _ r => not_congr (ih ha r)
    intro p q r
    simpa [Solver.Until,Host.Holds,Host.Over] using not_congr (until_agree fwd back triv neg r)
  | untilOp all a b ih il =>
    cases all <;> simp [alternate,Option.bind_eq_some_iff] at eq
    obtain ⟨_,ha,_,hb,rfl⟩ := eq
    exact until_agree fwd back (ih ha) (il hb)
  | next => contradiction

theorem alternate_iff {a b : Assertion} {rename : Nat → Option Nat} (free : idle m)
    (sep : separate m) (h : xs.Nodup) (bounds : ∀ i ∈ xs, i < n) (fits : xs.length ≤ k)
    (index : ∀ i j, rename i = some j → i-1 ∈ xs ∧ xs.idxOf (i-1) = j-1)
    (eq : alternate rename a = some b) :
    Host.Holds m a (initial m n) ↔ Host.Holds m b (initial m k) := by
  refine agree simulation (reverse_view sep h bounds fits) ?_ eq
    ⟨.initial,.initial,initial_view free (compact h bounds fits)⟩
  intro p q rel i j hit
  obtain ⟨mem,e⟩ := index _ _ hit
  rw [← e,rel.2.2.same _ mem]

end Fox.Flow.Zone.Cutoff
