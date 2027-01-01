import Fox.Flow.Zone.Independence

/- A rectangle specifies a set of local records and clock zones for each
   case. Keep a union of rectangles so correlations between cases survive
   disjunction, negation and arbitrary nesting of path operators. -/
namespace Fox.Flow.Zone.Independent

structure Rect (n : Nat) where
  columns : Vector Sets n

instance {n : Nat} : CoeFun (Rect n) (fun _ => Fin n → Sets) where
  coe x i := x.columns[i.val]

abbrev Family (n : Nat) := List (Rect n)

variable {n : Nat} {s : System} {p : Population}

-- Store the vector itself. A function returning a column can make the
-- compiler rebuild the entire vector at each lookup in a nested formula.
def tabulate (f : Fin n → Sets) : Rect n := ⟨Vector.ofFn f⟩

@[simp] theorem column (f : Fin n → Sets) (i : Fin n) : tabulate f i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

def Accept (s : System) (x : Rect n) (p : Population) :=
  ∀ i : Fin n, s.Mem (x i) #[p[i.val]!]

def Mem (s : System) (xs : Family n) (p : Population) :=
  ∃ x ∈ xs, Accept s x p

def contains (s : System) (xs : Family n) (p : Population) :=
  xs.any fun x => (List.finRange n).all fun i => s.contains (x i) #[p[i.val]!]

theorem contains_iff (xs : Family n) :
    contains s xs p ↔ Mem s xs p := by
  simp [contains,Mem,Accept,System.contains_iff]

@[simp] theorem mem_nil : ¬Mem s ([] : Family n) p := by simp [Mem]
@[simp] theorem mem_cons (x : Rect n) (xs : Family n) :
    Mem s (x::xs) p ↔ Accept s x p ∨ Mem s xs p := by simp [Mem,or_and_right,exists_or]
@[simp] theorem mem_append (xs ys : Family n) :
    Mem s (xs ++ ys) p ↔ Mem s xs p ∨ Mem s ys p := by simp [Mem,or_and_right,exists_or]
theorem mem_flatMap {α} (xs : List α) (f : α → Family n) :
    Mem s (xs.flatMap f) p ↔ ∃ x ∈ xs, Mem s (f x) p := by simp [Mem]; grind

def singleton (x : Rect n) : Family n :=
  if (List.finRange n).any (fun i => (x i).all List.isEmpty) then [] else [x]

theorem singleton_iff (x : Rect n) : Mem s (singleton x) p ↔ Accept s x p := by
  unfold singleton
  split
  · rename_i h
    obtain ⟨i,_,empty⟩ := List.any_eq_true.mp h
    exact iff_of_false mem_nil (fun inside => System.empty_of_all empty _ (inside i))
  · simp

def included (k : Nat) (x y : Rect n) :=
  (List.finRange n).all fun i => (diff k (x i) (y i)).all List.isEmpty

theorem included_sound {k : Nat} {x y : Rect n} (le : included k x y) (hx : Accept s x p) :
    Accept s y p := by
  intro i
  have empty := List.all_eq_true.mp le i (List.mem_finRange _)
  exact Classical.byContradiction fun no =>
    System.empty_of_all (s := s) empty _ ((s.diff_iff ..).mpr ⟨hx i,no⟩)

def prune (k : Nat) : Family n → Family n
  | [] => []
  | x::xs =>
    let ys := prune k xs
    if ys.any (included k x) then ys else x :: ys.filter (fun y => !included k y x)

theorem prune_iff (k : Nat) (xs : Family n) : Mem s (prune k xs) p ↔ Mem s xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prune,mem_cons,← ih]
    dsimp only
    split
    · rename_i h
      obtain ⟨y,mem,sub⟩ := List.any_eq_true.mp h
      exact (or_iff_right_of_imp fun hx => ⟨y,mem,included_sound sub hx⟩).symm
    rw [mem_cons]
    constructor
    · rintro (h|⟨y,mem,hy⟩)
      · exact .inl h
      · exact .inr ⟨y,(List.mem_filter.mp mem).1,hy⟩
    · rintro (h|⟨y,mem,hy⟩)
      · exact .inl h
      by_cases sub : included k y x
      · exact .inl (included_sound sub hy)
      · exact .inr ⟨y,by simp [mem,sub],hy⟩

def meet (k : Nat) (xs ys : Family n) : Family n :=
  prune k <| xs.flatMap fun x => ys.flatMap fun y =>
    singleton (tabulate fun i => intersection k (x i) (y i))

theorem meet_iff (k : Nat) (xs ys : Family n) :
    Mem s (meet k xs ys) p ↔ Mem s xs p ∧ Mem s ys p := by
  simp only [meet,prune_iff,mem_flatMap,singleton_iff,Accept,column,System.intersection_iff]
  unfold Mem Accept
  grind

-- Split by the first column outside the subtracted rectangle. Earlier
-- columns must satisfy both operands, later columns stay unchanged.
def subtract (k : Nat) (x y : Rect n) : Family n :=
  (List.finRange n).flatMap fun i => singleton (tabulate fun j =>
    if j < i then intersection k (x j) (y j)
    else if j = i then diff k (x j) (y j) else x j)

private theorem first {P : Fin n → Prop} (h : ¬∀ i, P i) :
    ∃ i, ¬ P i ∧ ∀ j < i, P j := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  suffices ∀ k, ∀ i : Fin n, i.val ≤ k → ¬P i → ∃ t, ¬P t ∧ ∀ j < t, P j from
    this _ i (Nat.le_refl _) hi
  intro k
  induction k with
  | zero =>
    intro i le bad
    exact ⟨i,bad,fun j hj => by omega⟩
  | succ k ih =>
    intro i le bad
    by_cases prior : ∀ j < i, P j
    · exact ⟨i,bad,prior⟩
    obtain ⟨j,hj⟩ := Classical.not_forall.mp prior
    obtain ⟨lt,no⟩ := Classical.not_imp.mp hj
    exact ih j (by omega) no

theorem subtract_iff (k : Nat) (x y : Rect n) :
    Mem s (subtract k x y) p ↔ Accept s x p ∧ ¬Accept s y p := by
  simp only [subtract,mem_flatMap,List.mem_finRange,true_and,singleton_iff,Accept,column]
  constructor
  · rintro ⟨i,h⟩
    constructor
    · intro j
      specialize h j
      split at h
      · exact ((s.intersection_iff ..).mp h).1
      split at h
      · exact ((s.diff_iff ..).mp h).1
      exact h
    · intro hy
      specialize h i
      rw [ite_eq_right (by omega),ite_eq_left rfl,System.diff_iff] at h
      exact h.2 (hy i)
  · rintro ⟨hx,hy⟩
    obtain ⟨i,miss,prior⟩ := first hy
    refine ⟨i,fun j => ?_⟩
    split
    · rename_i lt
      exact (s.intersection_iff ..).mpr ⟨hx j,prior j lt⟩
    split
    · subst j
      exact (s.diff_iff ..).mpr ⟨hx _,miss⟩
    exact hx j

def minus (k : Nat) (xs ys : Family n) : Family n :=
  ys.foldl (fun rem y => rem.flatMap fun x => subtract k x y) xs

theorem minus_iff (k : Nat) (xs ys : Family n) :
    Mem s (minus k xs ys) p ↔ Mem s xs p ∧ ¬Mem s ys p := by
  induction ys generalizing xs with
  | nil => simp [minus]
  | cons y ys ih =>
    change Mem s (minus k (xs.flatMap fun x => subtract k x y) ys) p ↔ _
    rw [ih,mem_flatMap,mem_cons]
    simp only [subtract_iff]
    unfold Mem
    grind

end Fox.Flow.Zone.Independent
