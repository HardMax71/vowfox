import Std

/- Edges record only successful batches. Totalize a sink for path
   quantification after computing deadlock. -/
namespace Fox.CTL

abbrev Graph := List (List Nat)
abbrev Nodes := List Nat

inductive Formula
  | atom (nodes : Nodes)
  | neg (p : Formula)
  | meet (p q : Formula)
  | next (all : Bool) (p : Formula)
  | untilOp (all : Bool) (p q : Formula)
  deriving Repr, Inhabited, DecidableEq

def Formula.union (p q : Formula) : Formula := .neg (.meet (.neg p) (.neg q))

def succ (g : Graph) (i : Nat) : Nodes :=
  match g[i]? with
  | some (j :: js) => j :: js
  | _ => [i]

def Closed (g : Graph) : Prop :=
  ∀ i, i < g.length → ∀ j ∈ succ g i, j < g.length

def wellFormed (g : Graph) : Bool :=
  !g.isEmpty && g.all (fun js => js.all (· < g.length))

-- Empty rows acquire a self-loop only in the path semantics. Their index
-- is already in bounds, so checking stored destinations is sufficient.
private theorem closed_of_wellFormed {g : Graph} (h : wellFormed g) : Closed g := by
  intro i hi j hj
  simp only [wellFormed, Bool.and_eq_true] at h
  have valid := List.all_eq_true.mp h.2 g[i] (List.getElem_mem hi)
  rw [succ, List.getElem?_eq_getElem hi] at hj
  cases eq : g[i] with
  | nil =>
    simp [eq] at hj
    exact hj ▸ hi
  | cons k ks =>
    rw [eq] at valid hj
    exact of_decide_eq_true (List.all_eq_true.mp valid j hj)

def Next (g : Graph) (all : Bool) (p : Nat → Prop) (i : Nat) : Prop :=
  if all then ∀ j ∈ succ g i, p j else ∃ j ∈ succ g i, p j

-- The inductive (least) solution. An infinite loop in p with no q is
-- never evidence of strong until, even when it has an exit to q.
inductive Until (g : Graph) (p q : Nat → Prop) : Bool → Nat → Prop where
  | now {b i} : q i → Until g p q b i
  | someStep {i j} : p i → j ∈ succ g i → Until g p q false j → Until g p q false i
  | allStep {i} : p i → (∀ j ∈ succ g i, Until g p q true j) → Until g p q true i

-- Relate the least fixed point to the usual infinite-path interpretation.
def Walk (g : Graph) (i : Nat) (x : Nat → Nat) :=
  x 0 = i ∧ ∀ n, x (n+1) ∈ succ g (x n)

def Visits (p q : Nat → Prop) (x : Nat → Nat) :=
  ∃ n, q (x n) ∧ ∀ k < n, p (x k)

def OnPaths (g : Graph) (p q : Nat → Prop) (b : Bool) (i : Nat) :=
  if b then ∀ x, Walk g i x → Visits p q x
  else ∃ x, Walk g i x ∧ Visits p q x

private theorem successor_exists (g : Graph) (i : Nat) : ∃ j, j ∈ succ g i := by
  unfold succ
  split <;> simp

private theorem walk_exists (g : Graph) (i : Nat) : ∃ x, Walk g i x := by
  let step := fun j => Classical.choose (successor_exists g j)
  let x : Nat → Nat := Nat.rec (motive := fun _ => Nat) i (fun _ j => step j)
  exact ⟨x,rfl,fun n => Classical.choose_spec (successor_exists g (x n))⟩

private theorem later {p q : Nat → Prop} {x : Nat → Nat} (h : p (x 0))
    (v : Visits p q (fun k => x (k+1))) : Visits p q x := by
  obtain ⟨n,hq,hp⟩ := v
  refine ⟨n+1,hq,?_⟩
  intro k hk
  cases k with
  | zero => exact h
  | succ k => exact hp k (by omega)

theorem Until.onPaths {g p q b i} (h : Until g p q b i) : OnPaths g p q b i := by
  induction h with
  | @now b i h =>
    cases b
    · obtain ⟨x,hx⟩ := walk_exists g i
      exact ⟨x,hx,0,hx.1.symm ▸ h,by simp⟩
    · intro x hx
      exact ⟨0,hx.1.symm ▸ h,by simp⟩
  | @someStep i j hp edge _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    let y : Nat → Nat := fun n => match n with | 0 => i | k+1 => x k
    refine ⟨y,⟨rfl,?_⟩,later hp h⟩
    intro k
    cases k with
    | zero => exact (show x 0 ∈ succ g i by rwa [hx.1])
    | succ k => exact hx.2 k
  | allStep hp _ ih =>
    intro x hx
    apply later (hx.1.symm ▸ hp)
    exact ih (x 1) (hx.1 ▸ hx.2 0) (fun k => x (k+1)) ⟨rfl,fun k => hx.2 (k+1)⟩

private theorem somePath {g i p q x} (hx : Walk g i x) (v : Visits p q x) :
    Until g p q false i := by
  obtain ⟨n,hq,hp⟩ := v
  induction n generalizing i x with
  | zero => exact .now (hx.1 ▸ hq)
  | succ n ih =>
    rw [← hx.1]
    exact .someStep (hp 0 (by omega)) (hx.2 0)
      (ih (i := x 1) (x := fun k => x (k+1)) ⟨rfl,fun k => hx.2 (k+1)⟩ hq (fun k hk => hp (k+1) (by omega)))

-- If all-successors until fails, choose a failing successor as long as
-- the left operand holds. The resulting walk cannot witness strong until.
private theorem allPaths {g i p q} (h : ∀ x, Walk g i x → Visits p q x) :
    Until g p q true i := by
  apply Classical.byContradiction
  intro fails
  have choose (j) : ∃ k ∈ succ g j,
      ¬Until g p q true j → p j → ¬Until g p q true k := by
    by_cases active : ¬Until g p q true j ∧ p j
    · apply Classical.byContradiction
      intro none
      exact active.1 (.allStep active.2 fun k hk =>
        Classical.byContradiction fun bad => none ⟨k,hk,fun _ _ => bad⟩)
    · obtain ⟨k,hk⟩ := successor_exists g j
      exact ⟨k,hk,fun bad hp => (active ⟨bad,hp⟩).elim⟩
  let x : Nat → Nat := Nat.rec (motive := fun _ => Nat) i (fun _ j => Classical.choose (choose j))
  obtain ⟨n,hq,hp⟩ := h x ⟨rfl,fun k => (Classical.choose_spec (choose (x k))).1⟩
  have bad (k) (hk : k ≤ n) : ¬Until g p q true (x k) := by
    induction k with
    | zero => exact fails
    | succ k ih =>
      exact (Classical.choose_spec (choose (x k))).2 (ih (by omega)) (hp k hk)
  exact bad n (Nat.le_refl _) (.now hq)

theorem until_paths {g p q b i} : Until g p q b i ↔ OnPaths g p q b i := by
  refine ⟨Until.onPaths,?_⟩
  cases b
  · intro h
    obtain ⟨x,hx,h⟩ := h
    exact somePath hx h
  · exact allPaths


def Holds (g : Graph) : Formula → Nat → Prop
  | .atom ns, i => i ∈ ns
  | .neg p, i => ¬ Holds g p i
  | .meet p q, i => Holds g p i ∧ Holds g q i
  | .next b p, i => Next g b (Holds g p) i
  | .untilOp b p q, i => OnPaths g (Holds g p) (Holds g q) b i

private def testNext (g : Graph) (all : Bool) (z : Nodes) (i : Nat) : Bool :=
  if all then (succ g i).all z.contains else (succ g i).any z.contains

def pre (g : Graph) (all : Bool) (z : Nodes) : Nodes :=
  (List.range g.length).filter (testNext g all z)

-- A state satisfying the right operand needs no successor check. Test
-- the other states directly, without building and searching a second list.
def step (g : Graph) (all : Bool) (left right z : Nodes) : Nodes :=
  (List.range g.length).filter fun i => right.contains i || (left.contains i && testNext g all z i)

def iterate (f : Nodes → Nodes) : Nat → Nodes → Nodes
  | 0, z => z
  | n+1, z =>
    let z' := f z
    if z' == z then z else iterate f n z'

def eval (g : Graph) : Formula → Nodes
  | .atom ns => ns
  | .neg p =>
    let xs := eval g p
    (List.range g.length).filter (!xs.contains ·)
  | .meet p q => (eval g p).filter (eval g q).contains
  | .next all p => pre g all (eval g p)
  | .untilOp all p q => iterate (step g all (eval g p) (eval g q)) g.length []

private theorem testNext_iff {g : Graph} {b z i} :
    testNext g b z i ↔ Next g b (· ∈ z) i := by
  cases b <;> simp [testNext,Next]

theorem pre_iff {g : Graph} {i} (hi : i < g.length) (b : Bool) (z : Nodes) :
    i ∈ pre g b z ↔ Next g b (· ∈ z) i := by
  simp [pre,hi,testNext_iff]

private theorem filter_mono {p q : Nat → Bool} (xs : Nodes)
    (h : ∀ i ∈ xs, p i = true → q i = true) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun i hi => h i (by simp [hi]))
    by_cases hp : p a = true
    · simp [hp, h a (by simp) hp, tail]
    · cases hq : q a
      · simpa [hp,hq] using tail
      · simpa [hp,hq] using tail.cons a

private theorem next_mono {g b i} {p q : Nat → Prop}
    (h : ∀ j ∈ succ g i, p j → q j) (hp : Next g b p i) : Next g b q i := by
  cases b
  · obtain ⟨j,hj,pj⟩ := hp
    exact ⟨j,hj,h j hj pj⟩
  · exact fun j hj => h j hj (hp j hj)

private theorem next_congr {g b i} {p q : Nat → Prop}
    (h : ∀ j ∈ succ g i, p j ↔ q j) : Next g b p i ↔ Next g b q i :=
  ⟨next_mono (fun j hj => (h j hj).mp), next_mono (fun j hj => (h j hj).mpr)⟩

theorem step_iff {g : Graph} {b p q z i} :
    i ∈ step g b p q z ↔ i < g.length ∧ (i ∈ q ∨ (i ∈ p ∧ Next g b (· ∈ z) i)) := by
  simp [step,testNext_iff]

private theorem growing (g : Graph) (b : Bool) (p q : Nodes) {x y : Nodes}
    (sub : x.Sublist y) : (step g b p q x).Sublist (step g b p q y) := by
  apply filter_mono
  intro i _ h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, testNext_iff] at h ⊢
  exact h.imp_right fun h => ⟨h.1,next_mono (fun _ _ h => sub.subset h) h.2⟩

-- There is room for at most |V| strict inclusions. Ordered sublists
-- avoid any assumption about the ordering or distinctness of atomic sets.
private theorem fixed {f : Nodes → Nodes} (n : Nat) (bounded : ∀ z, (f z).length ≤ n)
    (mono : ∀ {x y}, List.Sublist x y → List.Sublist (f x) (f y))
    (fuel : Nat) (z : Nodes) (start : z.Sublist (f z)) (room : n ≤ z.length + fuel) :
    f (iterate f fuel z) = iterate f fuel z := by
  induction fuel generalizing z with
  | zero =>
    exact (start.eq_of_length_le (Nat.le_trans (bounded z) (by simpa using room))).symm
  | succ k ih =>
    rw [iterate]
    dsimp only
    split
    · rename_i h; exact beq_iff_eq.mp h
    · rename_i h
      have strict : z.length < (f z).length :=
        Nat.lt_of_not_ge (fun le => h (beq_iff_eq.mpr (start.eq_of_length_le le).symm))
      exact ih _ (mono start) (by omega)

theorem until_fixed (g : Graph) (b : Bool) (p q : Nodes) :
    step g b p q (iterate (step g b p q) g.length []) =
      iterate (step g b p q) g.length [] := by
  apply fixed g.length _ (growing g b p q) _ _ (by simp) (by simp)
  intro z
  exact List.length_range (n := g.length) ▸ List.filter_sublist.length_le

private theorem iterate_invariant {f : Nodes → Nodes} (inv : Nodes → Prop)
    (keep : ∀ z, inv z → inv (f z)) (fuel : Nat) (z : Nodes) (start : inv z) :
    inv (iterate f fuel z) := by
  induction fuel generalizing z with
  | zero => exact start
  | succ k ih => rw [iterate]; dsimp only; split <;> first | exact start | exact ih _ (keep z start)

theorem until_correct {g : Graph} (closed : Closed g) (b : Bool)
    {p q : Nat → Prop} {left right : Nodes}
    (hp : ∀ i, i < g.length → (i ∈ left ↔ p i))
    (hq : ∀ i, i < g.length → (i ∈ right ↔ q i)) (i : Nat) (hi : i < g.length) :
    i ∈ iterate (step g b left right) g.length [] ↔ Until g p q b i := by
  constructor
  · have inv : ∀ j ∈ iterate (step g b left right) g.length [], Until g p q b j := by
      apply iterate_invariant (f := step g b left right) (fun z => ∀ j ∈ z, Until g p q b j)
      · intro z ih j mem
        obtain ⟨hj,now | ⟨a,next⟩⟩ := step_iff.mp mem
        · exact .now ((hq j hj).mp now)
        · cases b
          · obtain ⟨k,edge,hk⟩ := next
            exact .someStep ((hp j hj).mp a) edge (ih k hk)
          · exact .allStep ((hp j hj).mp a) (fun k edge => ih k (next k edge))
      · simp
    exact inv i
  · intro h
    induction h with
    | now base =>
      rw [← until_fixed]
      exact step_iff.mpr ⟨hi,.inl ((hq _ hi).mpr base)⟩
    | someStep here edge _ ih =>
      rw [← until_fixed]
      exact step_iff.mpr ⟨hi,.inr ⟨(hp _ hi).mpr here,_,edge,ih (closed _ hi _ edge)⟩⟩
    | allStep here _ ih =>
      rw [← until_fixed]
      exact step_iff.mpr ⟨hi,.inr ⟨(hp _ hi).mpr here,fun j e => ih j e (closed _ hi _ e)⟩⟩

theorem eval_correct {g : Graph} (closed : Closed g) (f : Formula) (i : Nat) (hi : i < g.length) :
    i ∈ eval g f ↔ Holds g f i := by
  induction f generalizing i with
  | atom => rfl
  | neg p ih => simp [eval,Holds,hi,ih i hi]
  | meet p q ih il => simp [eval,Holds,ih i hi,il i hi]
  | next b p ih =>
    rw [eval,Holds,pre_iff hi]
    exact next_congr (fun j edge => ih j (closed i hi j edge))
  | untilOp b p q ih il => exact (until_correct closed b ih il i hi).trans until_paths

abbrev Suite := List (Graph × List Formula)

def check (gs : Suite) : Bool :=
  gs.all fun (g,ps) => wellFormed g && ps.all fun p => (eval g p).contains 0

def Verified (gs : Suite) : Prop :=
  ∀ g ps, (g,ps) ∈ gs → 0 < g.length ∧ Closed g ∧ ∀ p ∈ ps, Holds g p 0

theorem check_sound {gs : Suite} (ok : check gs = true) : Verified gs := by
  intro g ps mem
  have h := List.all_eq_true.mp ok (g,ps) mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  have closed := closed_of_wellFormed h.1
  have size : 0 < g.length := by cases g <;> simp_all [wellFormed]
  exact ⟨size,closed,fun p hp => (eval_correct closed p 0 size).mp (h.2 p hp)⟩

end Fox.CTL
