import Observation

/- A mathematical reduction inside the local observation semantics.
   P n can mean that a fixed computation has halted by step n. Each
   query then runs only a bounded simulation. No theorem about machine
   encodings or the undecidability of halting is assumed or proved here. -/
namespace Limit
open Observation
variable {S : Type} (P : Nat → Bool)

def answer : Nat → Bool
  | 0 => false
  | n+1 => P n

/-- One start, one mode, an unobserved increment and one read-only probe. -/
def probe : Spec Nat Unit Unit Bool Unit where
  start _ x := x = 0
  mode _ := ()
  silent x y := y = x+1
  step x _ o y := o = answer P x ∧ y = x
  writes _ := False

def constant (initial : S) : Table S Unit Unit Bool Unit where
  enter _ := initial
  mode _ := ()
  emit _ _ := false
  update s _ := s

theorem hidden (n : Nat) : Pair (probe P) 0 n := by
  induction n with
  | zero => exact .start (h := ()) rfl rfl
  | succ n ih => exact .right ih (.inl rfl)

/-- A positive answer at n gives a conflict after n+1 silent increments. -/
theorem witness (n : Nat) (hit : P n = true) :
    Pair (probe P) 0 (n+1) ∧ ¬ agree (probe P) 0 (n+1) := by
  refine ⟨hidden P _, fun ok => ?_⟩
  have wrong : false = true :=
    ok.2 () false true 0 (n+1) ⟨rfl,rfl⟩ ⟨hit.symm,rfl⟩
  contradiction

theorem uniform_iff : uniform (probe P) ↔ ∀ n, P n = false := by
  constructor
  · intro ok n
    exact ((ok 0 (n+1) (hidden P _)).2 () false (P n) 0 (n+1)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩).symm
  · intro never x y _
    have no (n : Nat) : answer P n = false := by
      cases n with
      | zero => rfl
      | succ k => exact never k
    exact ⟨rfl,fun _ _ _ _ _ a b => (a.1.trans (no x)).trans (b.1.trans (no y)).symm⟩

theorem constant_iff (initial : S) :
    (∃ r, Match (probe P) (constant initial) r) ↔ ∀ n, P n = false := by
  constructor
  · rintro ⟨_,ok⟩
    exact (uniform_iff P).mp ok.necessary
  · intro never
    refine ⟨fun _ _ => True, fun _ _ _ => trivial, fun _ _ _ => rfl,
      fun _ _ _ _ _ => trivial, ?_⟩
    intro s x e o y _ move
    refine ⟨?_,fun _ => trivial,fun _ => trivial⟩
    have no : answer P x = false := by
      cases x with
      | zero => rfl
      | succ n => exact never n
    exact (move.1.trans no).symm

/-- The state type can have any positive cardinality, including one. -/
theorem fits_iff (S : Type) [Nonempty S] :
    fits (probe P) S ↔ ∀ n, P n = false := by
  constructor
  · rintro ⟨_,_,ok⟩
    exact (uniform_iff P).mp ok.necessary
  · intro never
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨constant s,(constant_iff P s).mpr never⟩

theorem finite_iff :
    (∃ k, fits (probe P) (Fin k)) ↔ ∀ n, P n = false := by
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact (uniform_iff P).mp ok.necessary
  · exact fun never => ⟨1,(fits_iff P (Fin 1)).mpr never⟩

#print axioms witness
#print axioms constant_iff
#print axioms fits_iff
#print axioms finite_iff

/- A separate limitation. Here the local observations determine every
   reply, yet no finite table can remember the required count. -/
namespace Approvals

inductive Event where
  | approve
  | withdraw

inductive Step : Nat → Event → Bool → Nat → Prop where
  | add (n) : Step n .approve true (n+1)
  | take (n) : Step (n+1) .withdraw true n
  | empty : Step 0 .withdraw false 0

def process : Spec Nat Unit Event Bool Unit where
  start _ n := n = 0
  mode _ := ()
  silent _ _ := False
  step := Step
  writes o := o = true

def counting : Table Nat Unit Event Bool Unit where
  enter _ := 0
  mode _ := ()
  emit n e := match e with
    | .approve => true
    | .withdraw => decide (n ≠ 0)
  update n e := match e with
    | .approve => n+1
    | .withdraw => n-1

theorem unbounded : Match process counting Eq := by
  refine ⟨fun _ _ h => Eq.symm h, fun _ _ _ => rfl, fun _ _ _ _ h => h.elim, ?_⟩
  intro s x e o y eq step
  subst s
  cases step <;> simp [counting,process]

variable {m : Table S Unit Event Bool Unit} {r : S → Nat → Prop}

theorem distinct (ok : Match process m r) {s : S} {i j : Nat}
    (hi : r s i) (hj : r s j) : i = j := by
  induction i generalizing s j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have wrong : false = true :=
        (ok.step _ _ _ _ _ hi Step.empty).1.symm.trans (ok.step _ _ _ _ _ hj (Step.take j)).1
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      have wrong : true = false :=
        (ok.step _ _ _ _ _ hi (Step.take i)).1.symm.trans (ok.step _ _ _ _ _ hj Step.empty).1
      contradiction
    | succ j =>
      exact congrArg Nat.succ (ih ((ok.step _ _ _ _ _ hi (Step.take i)).2.1 rfl)
        ((ok.step _ _ _ _ _ hj (Step.take j)).2.1 rfl))

theorem lower (ok : Match process m r) :
    ∃ f : Nat → S, ∀ i j, f i = f j → i = j := by
  let f : Nat → S := Nat.rec (m.enter ()) fun _ s => m.update s .approve
  have reaches (n : Nat) : r (f n) n := by
    induction n with
    | zero => exact ok.entry () _ rfl
    | succ n ih => exact (ok.step _ _ _ _ _ ih (Step.add n)).2.1 rfl
  exact ⟨f,fun i j same => distinct ok (same ▸ reaches i : r (f j) i) (reaches j)⟩

theorem no_finite (k : Nat) : ¬ fits process (Fin k) := by
  rintro ⟨_,_,ok⟩
  obtain ⟨f,separates⟩ := lower ok
  have unique : ((List.range (k+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun lt eq => (Nat.ne_of_lt lt) (separates _ _ eq))
  have le := unique.length_le_of_subset (l₂ := List.finRange k) (fun _ _ => List.mem_finRange _)
  rw [List.length_map,List.length_range,List.length_finRange] at le
  omega

#print axioms unbounded
#print axioms lower
#print axioms no_finite
end Approvals
end Limit
