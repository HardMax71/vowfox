import Fox.Migration.Entitlement.Balance

/- A research model for one running floor. Split a batch into one edge
   per matched credit, preserving the order inside the batch. Silent
   edges of weight zero may instead be contracted before this proof.
   The edge relation is an input. This file does not certify extraction. -/
namespace Potential
open Fox.Migration.Entitlement

abbrev Edges (S : Type) := S → Amount → S → Prop
variable {S : Type} {E : Edges S} {root : S}

inductive Arrive (E : Edges S) (root : S) : S → Int → Prop
  | start : Arrive E root root 0
  | step {s t e n} : Arrive E root s n → E s e t → Arrive E root t (n + (e.2 - e.1))

def Safe (E : Edges S) (root : S) :=
  ∀ s n, Arrive E root s n → 0 ≤ n

structure Certificate (E : Edges S) (root : S) where
  live : S → Prop
  credit : S → Nat
  initial : live root
  zero : credit root = 0
  edge : ∀ s e t, live s → E s e t →
    live t ∧ (credit t : Int) ≤ credit s + (e.2 - e.1)

theorem lower (c : Certificate E root) {s n} (h : Arrive E root s n) :
    c.live s ∧ (c.credit s : Int) ≤ n := by
  induction h with
  | start => exact ⟨c.initial,by simp [c.zero]⟩
  | step _ edge ih =>
    obtain ⟨ht,le⟩ := c.edge _ _ _ ih.1 edge
    exact ⟨ht,by have := ih.2; omega⟩

private theorem least {p : Nat → Prop} {n} (h : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j < n, p j
    · obtain ⟨j,lt,hit⟩ := smaller
      exact ih j lt hit
    · exact ⟨n,h,fun j hj => Nat.le_of_not_gt fun lt => smaller ⟨j,lt,hj⟩⟩

-- No finiteness assumption is needed for existence. Computing the
-- certificate by shortest paths does require a finite representation.
theorem exact_criterion : Safe E root ↔ Nonempty (Certificate E root) := by
  constructor
  · intro ok
    let live := fun s => ∃ n, Arrive E root s n
    have minimum (s) : ∃ k : Nat, live s →
        Arrive E root s k ∧ ∀ n, Arrive E root s n → (k : Int) ≤ n := by
      by_cases reached : live s
      · obtain ⟨n,here⟩ := reached
        have nonneg := ok _ _ here
        have hit : Arrive E root s n.toNat := by rwa [Int.toNat_of_nonneg nonneg]
        obtain ⟨k,arrival,best⟩ := least (p := fun j => Arrive E root s j) hit
        refine ⟨k,fun _ => ⟨arrival,?_⟩⟩
        intro j hj
        have pos := ok _ _ hj
        have := best j.toNat (by rwa [Int.toNat_of_nonneg pos])
        omega
      · exact ⟨0,fun h => False.elim (reached h)⟩
    let m s := Classical.choose (minimum s)
    have best s : live s → Arrive E root s (m s) ∧
        ∀ n, Arrive E root s n → (m s : Int) ≤ n := Classical.choose_spec (minimum s)
    have first : live root := ⟨0,.start⟩
    refine ⟨⟨live,m,first,?_,?_⟩⟩
    · have := (best _ first).2 0 .start
      omega
    · intro s e t hs edge
      have reach := Arrive.step (best _ hs).1 edge
      have ht : live t := ⟨_,reach⟩
      exact ⟨ht,(best _ ht).2 _ reach⟩
  · rintro ⟨c⟩ s n h
    have := (lower c h).2
    omega

inductive Walk (E : Edges S) : S → List Amount → Prop
  | nil {s} : Walk E s []
  | cons {s t e xs} : E s e t → Walk E t xs → Walk E s (e::xs)

def floor : Clause := ⟨"NoShortfall","points",floorTest,.running⟩

theorem promised (c : Certificate E root) {xs} (path : Walk E root xs) :
    Totals floor {} xs := by
  suffices ∀ s ys, Walk E s ys → ∀ b : Balance, c.live s →
      (c.credit s : Int) ≤ b.proposed - b.prior → Totals floor b ys from
    this _ _ path {} c.initial (by simp [c.zero])
  intro s ys walk
  induction walk with
  | nil => intros; trivial
  | @cons s t e tail edge _ ih =>
    intro b hs lo
    obtain ⟨ht,bound⟩ := c.edge s e t hs edge
    constructor
    · change ((if b.proposed + e.2 ≥ b.prior + e.1 then (1 : Int) else 0) == 1) = true
      rw [ite_eq_left (by omega)]
      rfl
    · apply ih _ ht
      change (c.credit t : Int) ≤ b.proposed + e.2 - (b.prior + e.1)
      omega

theorem every_credit (c : Certificate E root) {xs} (path : Walk E root xs)
    (i : Nat) (lo : 0 < i) (hi : i ≤ xs.length) :
    floor.accepts ((xs.take i).map Prod.fst).sum ((xs.take i).map Prod.snd).sum :=
  prefixes rfl (promised c path) i lo hi

-- False is Pending, true is Active. Each cycle starts with the
-- favourable credit. Changing the live root changes the answer.
def rewards (first : Int) : Edges Bool := fun s e t =>
  t = !s ∧ e = (50,if s then 10 else first)

def rewardProof {first : Int} (ok : 90 ≤ first) : Certificate (rewards first) false where
  live _ := True
  credit s := if s then 40 else 0
  initial := trivial
  zero := rfl
  edge := by
    rintro s e t _ ⟨rfl,rfl⟩
    cases s <;> simp
    omega

theorem too_little : ¬ Safe (rewards 89) false := by
  intro safe
  have h : Arrive (rewards 89) false true (0 + (89-50)) :=
    .step (e := (50,89)) .start ⟨rfl,rfl⟩
  have := safe _ _ (.step (t := false) (e := (50,10)) h ⟨rfl,rfl⟩)
  contradiction

theorem wrong_root : ¬ Safe (rewards 92) true := by
  intro safe
  have := safe _ _ (.step (t := false) (e := (50,10)) .start ⟨rfl,rfl⟩)
  contradiction

#print axioms exact_criterion
#print axioms every_credit
#print axioms rewardProof
#print axioms too_little
#print axioms wrong_root
end Potential
