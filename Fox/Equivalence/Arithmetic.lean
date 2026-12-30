import Fox.Equivalence.Guards

/- Partition the integer line at changes of truth. Comparisons on the
   same difference share a line. Relations then checks joint bounds
   on the resulting rows. -/
namespace Fox.Equivalence.Arithmetic
open Guards
local instance : BEq Expr := instBEqOfDecidableEq

structure Axis where
  left : Expr
  right : Expr
  deriving DecidableEq

local instance : BEq Axis := instBEqOfDecidableEq

def Axis.value (k : Axis) (ρ : Assignment) := k.left.val ρ - k.right.val ρ

-- Equality occupies the single integer between two consecutive cuts.
inductive TestAt where
  | below (n : Int)
  | above (n : Int)
  | equal (n : Int)

def TestAt.eval (x : Int) : TestAt → Bool
  | .below c => decide (x < c)
  | .above c => decide (x > c)
  | .equal c => decide (x = c)

def TestAt.cuts : TestAt → List Int
  | .below c => [c]
  | .above c => [c+1]
  | .equal c => [c,c+1]

private theorem TestAt.stable {x y : Int} (t : TestAt)
    (same : ∀ c ∈ t.cuts, x < c ↔ y < c) : t.eval x = t.eval y := by
  apply Bool.eq_iff_iff.mpr
  cases t <;> simp [eval,cuts] at * <;> omega

-- A constant shift belongs in the threshold. No SMT or host arithmetic
-- is used to establish a relation between two different expressions.
def shift : Expr → Expr × Int
  | .num c => (.num 0,c)
  | .op "+" x (.num c) => let (t,n) := shift x; (t,n+c)
  | .op "+" (.num c) x => let (t,n) := shift x; (t,n+c)
  | .op "-" x (.num c) => let (t,n) := shift x; (t,n-c)
  | x => (x,0)

private theorem shifted (ρ : Assignment) (e : Expr) :
    (shift e).1.val ρ + (shift e).2 = e.val ρ := by
  fun_induction shift e <;> simp_all only [Expr.val] <;> omega

-- Write constants on the right, and x - y in the same order for
-- comparisons between two fields. Any choice of order is sound.
private def reverse (x y : Expr) :=
  match x,y with
  | .var a,.var b => decide (b < a)
  | .num 0,_ => true
  | _,_ => false

structure Predicate where
  axis : Axis
  test : TestAt

def compare (eq : Bool) (x y : Expr) : Predicate :=
  let (a,u) := shift x
  let (b,v) := shift y
  if reverse a b then
    ⟨⟨b,a⟩,if eq then .equal (u-v) else .above (u-v)⟩
  else
    ⟨⟨a,b⟩,if eq then .equal (v-u) else .below (v-u)⟩

def Predicate.value (p : Predicate) (ρ : Assignment) := p.test.eval (p.axis.value ρ)

private theorem agreeBool {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by simp [h]

private theorem compare_value (ρ : Assignment) (eq : Bool) (x y : Expr) :
    (compare eq x y).value ρ =
      (if eq then decide (x.val ρ = y.val ρ) else decide (x.val ρ < y.val ρ)) := by
  have hx := shifted ρ x
  have hy := shifted ρ y
  unfold compare
  dsimp only
  cases eq <;> split <;> simp [Predicate.value,Axis.value,TestAt.eval] <;>
    first | omega | apply agreeBool; omega

-- Lowering already eliminated the other order relations. Any opaque
-- predicate is true exactly when the evaluator returns one.
def describe : Expr → Predicate
  | .op "<" x y => compare false x y
  | .op "==" x y => compare true x y
  | e => compare true e (.num 1)

theorem correct (ρ : Assignment) (e : Expr) :
    (describe e).value ρ = truth ρ e := by
  apply Bool.eq_iff_iff.mpr
  unfold describe
  split <;> simp [compare_value,truth,Expr.holds,Expr.val] <;> exact decide_eq_true_iff


-- Add the last integer before a boundary and the first one after it.
-- This avoids sorting, sentinels and any assumption on the sign of a value.
def points : List Int → List Int
  | [] => [0]
  | c :: cs => (c-1) :: c :: points cs

theorem point (cs : List Int) (x : Int) :
    ∃ y ∈ points cs, ∀ c ∈ cs, y < c ↔ x < c := by
  induction cs with
  | nil => exact ⟨0,List.mem_cons_self,by simp⟩
  | cons c cs ih =>
    obtain ⟨y,mem,same⟩ := ih
    -- Moving the old representative towards x cannot cross an old cut.
    have between (z : Int) (inside : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x))
        (now : z < c ↔ x < c) : ∀ k ∈ c :: cs, z < k ↔ x < k := by
      intro k h
      rcases List.mem_cons.mp h with rfl | hk
      · exact now
      · have := same k hk
        omega
    by_cases h : y < c ↔ x < c
    · exact ⟨y,by simp [points,mem],between y (by omega) h⟩
    by_cases lt : x < c
    · exact ⟨c-1,List.mem_cons_self,between (c-1) (by omega) (by omega)⟩
    · exact ⟨c,by simp [points],between c (by omega) (by omega)⟩

-- Extract only mandatory conjuncts from the shared route domain.
-- A disjunction is never an assumption on either of its branches.
def facts : Test → List (Expr × Bool)
  | .both p q => facts p ++ facts q
  | .atom e => [(e,true)]
  | .neg (.atom e) => [(e,false)]
  | _ => []

theorem required {u : Valuation} (p : Test) (valid : p.eval u) :
    ∀ f ∈ facts p, u f.1 = f.2 := by
  induction p with
  | both x y left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
    simp only [facts,List.mem_append]
    exact fun f h => h.elim (left l f) (right r f)
  | neg t => cases t <;> simp_all [facts,Test.eval]
  | _ => simp_all [facts,Test.eval]

def axis (e : Expr) := (describe e).axis

def candidates (k : Axis) (tests : List Expr) :=
  if k.left = k.right then [0] else
    (points (tests.flatMap fun e => (describe e).test.cuts)).eraseDups

private theorem covers_axis (k : Axis) (tests : List Expr) (ρ : Assignment) :
    ∃ n ∈ candidates k tests, ∀ e ∈ tests, axis e = k →
      (describe e).test.eval n = truth ρ e := by
  have choose : ∃ n ∈ candidates k tests, ∀ e ∈ tests,
      (describe e).test.eval n = (describe e).test.eval (k.value ρ) := by
    unfold candidates
    split
    · rename_i h
      exact ⟨0,List.mem_cons_self,by simp [Axis.value,h]⟩
    obtain ⟨n,mem,same⟩ := point (tests.flatMap fun e => (describe e).test.cuts) (k.value ρ)
    exact ⟨n,List.mem_eraseDups.mpr mem,fun e he =>
      TestAt.stable _ (fun c hc => same c (List.mem_flatMap.mpr ⟨e,he,hc⟩))⟩
  obtain ⟨n,mem,h⟩ := choose
  exact ⟨n,mem,fun e he eq => (h e he).trans (eq ▸ correct ρ e)⟩

-- Each row contains precisely the true atoms of this group. Different
-- integer intervals can give the same row, particularly for equality.
abbrev Row := List Expr

def patterns (keys : List Expr) (domain : Test) (k : Axis) : List Row :=
  let tests := keys.filter (fun e => decide (axis e = k))
  let bounds := (facts domain).filter fun f => decide (axis f.1 = k)
  let ns := candidates k (tests ++ bounds.map Prod.fst)
  let valid := ns.filter fun n =>
    bounds.all fun f => (describe f.1).test.eval n == f.2
  (valid.map fun n => tests.filter (fun e => (describe e).test.eval n)).eraseDups

theorem covers_patterns (keys : List Expr) {domain : Test} (k : Axis) {ρ : Assignment}
    (valid : domain.eval (truth ρ)) :
    ∃ row ∈ patterns keys domain k, ∀ e ∈ keys, axis e = k → decide (e ∈ row) = truth ρ e := by
  let tests := keys.filter (fun e => decide (axis e = k))
  let bounds := (facts domain).filter fun f => decide (axis f.1 = k)
  obtain ⟨n,mem,same⟩ := covers_axis k (tests ++ bounds.map Prod.fst) ρ
  refine ⟨tests.filter (fun e => (describe e).test.eval n),
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩),?_⟩
  · apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨fact,eq⟩ := List.mem_filter.mp hf
    exact beq_iff_eq.mpr ((same f.1 (List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
      (of_decide_eq_true eq)).trans (required domain valid f fact))
  · intro e he eq
    have ht : e ∈ tests := List.mem_filter.mpr ⟨he,decide_eq_true eq⟩
    apply Bool.eq_iff_iff.mpr
    simp [ht,same e (List.mem_append_left _ ht) eq]


abbrev Groups := List (Axis × List Row)

def groups (keys : List Expr) (domain : Test) : Groups :=
  (keys.map axis).eraseDups.map fun k => (k,patterns keys domain k)

def size : Groups → Nat
  | [] => 1
  | (_,rows) :: gs => rows.length * size gs

def product : Groups → List Valuation
  | [] => [fun _ => false]
  | (k,rs) :: gs =>
    let tail := product gs
    rs.flatMap fun row => tail.map fun v e =>
      if axis e = k then decide (e ∈ row) else v e

theorem product_size (gs : Groups) : (product gs).length = size gs := by
  induction gs with
  | nil => rfl
  | cons pair gs ih =>
    obtain ⟨k,rs⟩ := pair
    simp [product,size,List.length_flatMap,ih]
    induction rs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem covers (keys : List Expr) (domain : Test) (ρ : Assignment)
    (valid : domain.eval (truth ρ)) :
    ∃ v ∈ product (groups keys domain), ∀ e ∈ keys, v e = truth ρ e := by
  have partialCover (ks : List Axis) :
      ∃ v ∈ product (ks.map fun k => (k,patterns keys domain k)),
        ∀ e ∈ keys, axis e ∈ ks → v e = truth ρ e := by
    induction ks with
    | nil => exact ⟨_,List.mem_cons_self,by simp⟩
    | cons k ks ih =>
      obtain ⟨v,hv,same⟩ := ih
      obtain ⟨row,hr,agrees⟩ := covers_patterns keys k valid
      refine ⟨fun e => if axis e = k then decide (e ∈ row) else v e,
        List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
      intro e he hk
      dsimp only
      split
      · exact agrees e he (by assumption)
      · rename_i other
        exact same e he ((List.mem_cons.mp hk).resolve_left other)
  obtain ⟨v,hv,h⟩ := partialCover (keys.map axis).eraseDups
  exact ⟨v,hv,fun e he => h e he (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))⟩

end Fox.Equivalence.Arithmetic
