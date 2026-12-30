import Std

/- The parent sees anonymous final reports followed by a trusted seal.
   Every finite list is a possible population. Only the answer on sealing
   is observed. A finite list bounds reachable rows, even if a convenient
   mathematical encoding of a row uses a larger ambient type. -/
namespace Population

variable {A O : Type}

structure Parent (A O : Type) where
  S : Type
  first : S
  step : S → A → S
  finish : S → O

def state (p : Parent A O) (w : List A) := w.foldl p.step p.first
def answer (p : Parent A O) (w : List A) := p.finish (state p w)
def bounded (p : Parent A O) := ∃ rows : List p.S, ∀ w, state p w ∈ rows
def exactOnce (f : List A → O) := ∃ p, bounded p ∧ ∀ w, answer p w = f w

def residual (f : List A → O) (w : List A) := fun v => f (w ++ v)

theorem exchange (p : Parent A O) {u v : List A} (h : state p u = state p v)
    (z : List A) : answer p (u ++ z) = answer p (v ++ z) := by
  unfold answer state
  rw [List.foldl_append, List.foldl_append, show u.foldl p.step p.first = _ from h]
  rfl

theorem repeated (p : Parent A O) (finite : bounded p) (a : A) :
    ∃ i j : Nat, i < j ∧ state p (List.replicate i a) = state p (List.replicate j a) := by
  obtain ⟨rows,all⟩ := finite
  apply Classical.byContradiction
  intro no
  let seq := fun i => state p (List.replicate i a)
  have diff : ((List.range (rows.length+1)).map seq).Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun {i j} lt eq => no ⟨i,j,lt,eq⟩
  have le := diff.length_le_of_subset (l₂ := rows) (by
    intro s mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact all _)
  simp at le
  omega

/-- After i occurrences of a, a further j-i copies have no effect,
    uniformly over every suffix. -/
def periodic (f : List A → O) :=
  ∀ a : A, ∃ i j : Nat, i < j ∧
    residual f (List.replicate i a) = residual f (List.replicate j a)

theorem necessary (f : List A → O) (ok : exactOnce f) : periodic f := by
  obtain ⟨p,finite,correct⟩ := ok
  intro a
  obtain ⟨i,j,lt,h⟩ := repeated p finite a
  refine ⟨i,j,lt,funext fun z => ?_⟩
  unfold residual
  rw [← correct, ← correct, exchange p h]

theorem appendRight {f : List A → O} {u v : List A}
    (eq : residual f u = residual f v) (z : List A) :
    residual f (u ++ z) = residual f (v ++ z) := by
  funext t
  simpa only [residual,List.append_assoc] using congrFun eq (z ++ t)

theorem shrink {f : List A → O} {a : A} {i j : Nat} (lt : i < j)
    (eq : residual f (List.replicate i a) = residual f (List.replicate j a)) (n : Nat) :
    ∃ k < j, residual f (List.replicate n a) = residual f (List.replicate k a) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < j
    · exact ⟨n,small,rfl⟩
    obtain ⟨k,hk,h⟩ := ih (i + (n-j)) (by omega)
    have red := appendRight eq.symm (List.replicate (n-j) a)
    rw [List.replicate_append_replicate,List.replicate_append_replicate,
      show j + (n-j) = n by omega] at red
    exact ⟨k,hk,red.trans h⟩

def observer (f : List A → O) : Parent A O :=
  ⟨List A → O,f,fun r a v => r (a :: v),fun r => r []⟩

theorem observes (f : List A → O) (w : List A) :
    state (observer f) w = residual f w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => exact ih (fun v => f (a :: v))

section
variable [DecidableEq A]

def symmetric (f : List A → O) :=
  ∀ u v : List A, (∀ a, u.count a = v.count a) → f u = f v

theorem swaps {f : List A → O} (symm : symmetric f) (u v : List A) :
    residual f (u ++ v) = residual f (v ++ u) := by
  funext z
  apply symm
  intro a
  simp only [List.count_append,Nat.add_comm (u.count a) (v.count a)]

theorem group {f : List A → O} (symm : symmetric f) (a : A) (w : List A) :
    residual f w =
      residual f (List.replicate (w.count a) a ++ w.filter (· != a)) := by
  funext z
  apply symm
  intro b
  simp only [List.count_append,List.count_replicate]
  by_cases eq : b = a
  · subst b
    have zero : (w.filter (· != a)).count a = 0 := by
      rw [List.count_eq_zero]
      simp
    simp [zero]
  · have same : (w.filter (· != a)).count b = w.count b :=
      List.count_filter (by simp [eq])
    simp [same, Ne.symm eq]

theorem cover {f : List A → O} (symm : symmetric f) (per : periodic f) (alpha : List A) :
    ∃ words : List (List A), ∀ w : List A, w ⊆ alpha →
      ∃ v ∈ words, residual f w = residual f v := by
  induction alpha with
  | nil =>
    refine ⟨[[]],fun w sub => ⟨[],by simp,?_⟩⟩
    cases w with
    | nil => rfl
    | cons a w => exact False.elim (by simpa using sub (List.mem_cons_self (a := a) (l := w)))
  | cons a alpha ih =>
    obtain ⟨words,ok⟩ := ih
    obtain ⟨i,j,lt,eq⟩ := per a
    refine ⟨(List.range j).flatMap (fun n => words.map (List.replicate n a ++ ·)),?_⟩
    intro w sub
    let tail := w.filter (· != a)
    have rest : tail ⊆ alpha := by
      intro b hb
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hb
      exact (List.mem_cons.mp (sub mem)).resolve_left (by simpa using ne)
    obtain ⟨v,hv,agree⟩ := ok tail rest
    obtain ⟨n,hn,reduce⟩ := shrink lt eq (w.count a)
    refine ⟨List.replicate n a ++ v, List.mem_flatMap.mpr
      ⟨n,List.mem_range.mpr hn,List.mem_map.mpr ⟨v,hv,rfl⟩⟩, ?_⟩
    exact (group symm a w).trans ((appendRight reduce tail).trans
      ((swaps symm _ tail).trans ((appendRight agree _).trans (swaps symm v _))))

theorem criterion (alpha : List A) (all : ∀ a, a ∈ alpha)
    (f : List A → O) (symm : symmetric f) : exactOnce f ↔ periodic f := by
  refine ⟨necessary f,fun per => ?_⟩
  obtain ⟨words,ok⟩ := cover symm per alpha
  refine ⟨observer f,⟨words.map (residual f),?_⟩,?_⟩
  · intro w
    obtain ⟨v,hv,eq⟩ := ok w (fun {_} _ => all _)
    rw [observes,eq]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  · intro w
    unfold answer
    rw [observes]
    change f (w ++ []) = f w
    simp


/-- The receiving desk sees only final result categories. Each genuine
    report may have been delivered any positive number of times. -/
def retransmit (raw seen : List A) :=
  ∀ a, raw.count a ≤ seen.count a ∧ (a ∈ seen → a ∈ raw)

def robust (f : List A → O) (p : Parent A O) :=
  ∀ raw seen, retransmit raw seen → answer p seen = f raw

def supportOnly (f : List A → O) :=
  ∀ u v : List A, (∀ a, a ∈ u ↔ a ∈ v) → f u = f v

/-- Impossible even with unlimited parent memory if duplicates hide
    multiplicity needed by the rule. -/
theorem anonymous {f : List A → O} {p : Parent A O} (h : robust f p) : supportOnly f := by
  intro u v eq
  have left : retransmit u (u ++ v) := by
    intro a
    simp [List.count_append,← eq a]
  have right : retransmit v (u ++ v) := by
    intro a
    simp [List.count_append,eq a]
  exact (h u _ left).symm.trans (h v _ right)

/-- One extra copy in the entire case already forces the full collapse.
    This argument needs all population sizes and all delivery orders. -/
def oneExtra (f : List A → O) :=
  ∀ (a : A) (w : List A), a ∈ w → f (a :: w) = f w

theorem single_copy (f : List A → O) (symm : symmetric f) :
    oneExtra f ↔ supportOnly f := by
  constructor
  · intro stable
    have drop (u v : List A) (sub : u ⊆ v) : f (u ++ v) = f v := by
      induction u with
      | nil => rfl
      | cons a u ih =>
        rw [List.cons_append, stable a _ (List.mem_append_right _ (sub List.mem_cons_self))]
        exact ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
    intro u v eq
    have swap : f (v ++ u) = f (u ++ v) :=
      symm _ _ (by intro a; simp [List.count_append,Nat.add_comm])
    exact ((drop v u (fun {_} h => (eq _).mpr h)).symm.trans swap).trans
      (drop u v (fun {_} h => (eq _).mp h))
  · intro set a w mem
    apply set
    intro b
    rw [List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h.symm ▸ mem) id, Or.inr⟩

#print axioms single_copy

/-- Local edits, observed through every possible continuation. -/
def commute (f : List A → O) :=
  ∀ (u : List A) (a b : A) (z : List A),
    f (u ++ a :: b :: z) = f (u ++ b :: a :: z)

def duplicate (f : List A → O) :=
  ∀ (u : List A) (a : A) (z : List A),
    f (u ++ a :: a :: z) = f (u ++ a :: z)

theorem swap_test (f : List A → O) : commute f ↔ symmetric f := by
  constructor
  · intro test u v eq
    have each (x y : List A) (perm : x.Perm y) (pre : List A) :
        f (pre ++ x) = f (pre ++ y) := by
      induction perm generalizing pre with
      | nil => rfl
      | cons a _ h =>
        simpa using h (pre ++ [a])
      | swap _ _ _ => exact test _ _ _ _
      | trans _ _ left right => exact (left pre).trans (right pre)
    exact each u v (List.perm_iff_count.mpr eq) []
  · intro symm u a b z
    exact symm _ _ ((List.Perm.swap b a z).append_left u).count_eq

theorem local_test (f : List A → O) :
    (commute f ∧ duplicate f) ↔ supportOnly f := by
  constructor
  · rintro ⟨swap,copy⟩
    have symm := (swap_test f).mp swap
    apply (single_copy f symm).mp
    intro a w mem
    obtain ⟨u,z,rfl⟩ := List.append_of_mem mem
    apply Eq.trans _ (copy u a z)
    apply symm
    intro b
    simp only [List.count_cons,List.count_append]
    omega
  · intro set
    constructor
    · intro u a b z
      apply set
      intro c
      simp only [List.mem_append,List.mem_cons]
      grind
    · intro u a z
      apply set
      intro c
      simp only [List.mem_append,List.mem_cons]
      grind

#print axioms swap_test
#print axioms local_test

/-- Finite categories suffice for an anonymous retry-safe parent if
    every set of categories determines a unique required answer. -/
theorem retries (alpha : List A) (all : ∀ a, a ∈ alpha) (f : List A → O) :
    (∃ p, bounded p ∧ robust f p) ↔ supportOnly f := by
  constructor
  · rintro ⟨p,_,h⟩
    exact anonymous h
  · intro set
    have symm : symmetric f := by
      intro u v eq
      apply set
      intro a
      rw [← List.count_pos_iff, ← List.count_pos_iff,eq]
    have per : periodic f := by
      intro a
      refine ⟨1,2,by decide,funext fun z => set _ _ ?_⟩
      intro b
      simp
    obtain ⟨p,finite,ok⟩ := (criterion alpha all f symm).mpr per
    refine ⟨p,finite,fun raw seen sub => (ok seen).trans (set seen raw ?_)⟩
    intro a
    exact ⟨(sub a).2,fun mem =>
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr mem) (sub a).1)⟩
end

/-- With no seal, the parent sees one dispatch per child, followed by
    one completion per returning child. Probe after any legal prefix. -/
theorem no_seal (p : Parent Bool Bool) (finite : bounded p) :
    ¬ ∀ n k : Nat, k ≤ n →
      answer p (List.replicate n true ++ List.replicate k false) = decide (k = n) := by
  intro ok
  obtain ⟨i,j,lt,h⟩ := repeated p finite true
  have conflict := exchange p h (List.replicate i false)
  rw [ok i i (by omega), ok j i (by omega)] at conflict
  simp [Nat.ne_of_lt lt] at conflict

/-- A trusted seal cannot compute the balance of two unbounded counts. -/
theorem no_majority : ¬ exactOnce (fun w : List Bool => decide (w.count true > w.count false)) := by
  intro h
  obtain ⟨i,j,lt,eq⟩ := necessary _ h true
  have conflict := congrFun eq (List.replicate i false)
  simp [residual,List.count_replicate,lt] at conflict

#print axioms criterion
#print axioms anonymous
#print axioms retries
#print axioms no_seal
#print axioms no_majority
end Population
