import Fox.Equivalence.Arithmetic
import Fox.Flow.Zone.Matrix

/- Reuse the timer solver's difference bounds. The variables here are
   integer expression values, so no reference clock or delay is needed. -/
namespace Fox.Equivalence.Relations
open Arithmetic
open Flow
local instance : BEq Expr := instBEqOfDecidableEq

structure Literal where
  i : Nat
  j : Nat
  test : TestAt
  sign : Bool

namespace Literal

def holds (l : Literal) (v : Zone.Valuation) : Prop :=
  l.test.eval (v l.i - v l.j) = l.sign

-- False equalities would require a disjunction. Defer those until the
-- other bounds have been closed and may already force equality.
def bounds (l : Literal) : Zone.Matrix :=
  match l.test,l.sign with
  | .below c,true => [⟨l.i,l.j,c-1⟩]
  | .below c,false => [⟨l.j,l.i,-c⟩]
  | .above c,true => [⟨l.j,l.i,-c-1⟩]
  | .above c,false => [⟨l.i,l.j,c⟩]
  | .equal c,true => [⟨l.i,l.j,c⟩,⟨l.j,l.i,-c⟩]
  | .equal _,false => []

def forced (l : Literal) (z : Zone.Matrix) : Bool :=
  match l.test,l.sign with
  | .equal c,false => Zone.inside z [⟨l.i,l.j,c⟩,⟨l.j,l.i,-c⟩]
  | _,_ => false

theorem sat {l : Literal} {v} (h : l.holds v) : Zone.Sat l.bounds v := by
  obtain ⟨i,j,t,b⟩ := l
  cases t <;> cases b <;>
    simp [holds,TestAt.eval,bounds,Zone.Bound.holds,Zone.Sat] at * <;> omega

theorem free {l : Literal} {v z} (h : l.holds v) (hz : Zone.Sat z v) : ¬ l.forced z := by
  intro bad
  unfold forced at bad
  split at bad
  · have eq := Zone.inside_sound bad hz
    simp [holds, *, TestAt.eval,Zone.sat_cons,Zone.Bound.holds] at h eq
    omega
  · contradiction

end Literal

-- Use a common index for identical expressions in different comparisons.
private def literal (ts : List Expr) (f : Expr × Bool) : Option Literal :=
  let p := describe f.1
  if p.axis.left ∈ ts ∧ p.axis.right ∈ ts then
    some ⟨ts.idxOf p.axis.left,ts.idxOf p.axis.right,p.test,f.2⟩
  else none

private def values (ts : List Expr) (ρ : Assignment) : Zone.Valuation :=
  fun i => (ts[i]?.getD default).val ρ

private theorem read {ts : List Expr} {e : Expr} (mem : e ∈ ts) (ρ : Assignment) :
    values ts ρ (ts.idxOf e) = e.val ρ := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  unfold values
  simp [List.getElem?_eq_getElem lt]

private theorem explains {ts : List Expr} {ρ : Assignment} {f l}
    (ok : literal ts f = some l) (h : Guards.truth ρ f.1 = f.2) : l.holds (values ts ρ) := by
  simp only [literal] at ok
  split at ok
  · rename_i mem
    cases ok
    simp only [Literal.holds,read mem.1,read mem.2]
    exact (Arithmetic.correct ρ f.1).trans h
  · contradiction


private def consistent (ts : List Expr) (fs : List (Expr × Bool)) :=
  let ls := fs.filterMap (literal ts)
  let z := Zone.close ts.length (ls.flatMap Literal.bounds)
  !Zone.inconsistent z && !(ls.any (·.forced z))

private theorem consistent_of {fs} (ts : List Expr) (ρ : Assignment)
    (ok : ∀ f ∈ fs, Guards.truth ρ f.1 = f.2) : consistent ts fs := by
  let ls := fs.filterMap (literal ts)
  let v := values ts ρ
  have good : ∀ l ∈ ls, l.holds v := by
    intro l hl
    obtain ⟨f,mem,eq⟩ := List.mem_filterMap.mp hl
    exact explains eq (ok _ mem)
  have hz : Zone.Sat (Zone.close ts.length (ls.flatMap Literal.bounds)) v := by
    apply (Zone.close_iff ..).mpr
    intro b hb
    obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp hb
    exact Literal.sat (good l hl) _ e
  simp only [consistent,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · exact fun bad => Zone.inconsistent_empty bad v hz
  · intro bad
    obtain ⟨l,mem,forced⟩ := List.any_eq_true.mp bad
    exact Literal.free (good l mem) hz forced

-- Closure is optional. Limit the cost of closing a matrix per cell.
def termLimit := 6

def terms (ks : List Expr) :=
  (.num 0 :: ks.flatMap fun e => [(axis e).left,(axis e).right]).eraseDups

abbrev Facts := List (Expr × Bool)

def Holds (ρ : Assignment) (fs : Facts) := ∀ f ∈ fs, Guards.truth ρ f.1 = f.2

def cell (keys : List Expr) (domain : Guards.Test) (v : Guards.Valuation) : Facts :=
  (keys.map fun k => (k,v k)) ++ Arithmetic.facts domain

theorem holds_cell {keys : List Expr} {domain : Guards.Test} {v : Guards.Valuation}
    {ρ : Assignment} (valid : domain.eval (Guards.truth ρ))
    (same : ∀ e ∈ keys, v e = Guards.truth ρ e) : Holds ρ (cell keys domain v) := by
  intro f h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (same _ he).symm
  exact Arithmetic.required domain valid f h

-- Try to refute x ≠ y using this cell. Give both endpoints priority.
-- Omitting other terms can only lose opportunities to prove equality.
def forcesEqual (fs : Facts) (x y : Expr) : Bool :=
  let query := Expr.op (.cmp .eq) x y
  let ts := (terms (query :: fs.map Prod.fst)).take termLimit
  !consistent ts ((query,false) :: fs)

theorem forced_value {fs : Facts} {x y : Expr} {ρ : Assignment}
    (valid : Holds ρ fs) (ok : forcesEqual fs x y) : x.val ρ = y.val ρ := by
  apply Classical.byContradiction
  intro ne
  simp only [forcesEqual,Bool.not_eq_true',Bool.eq_false_iff] at ok
  apply ok
  apply consistent_of _ ρ
  intro f h
  rcases List.mem_cons.mp h with rfl | h
  · simp [Guards.truth,Expr.holds,Expr.val,ne]
  exact valid _ h

-- A disequality can remove the last competing value on an integer
-- interval. Difference bounds alone cannot express the missing point.
def fixedByCuts (fs : Facts) (x y : Expr) :=
  let q := Expr.op (.cmp .eq) x y
  let k := axis q
  let localFacts := fs.filter fun f => decide (axis f.1 = k)
  localFacts.any (fun f => !f.2 && match (describe f.1).test with
      | .equal _ => true
      | _ => false) &&
    (candidates k (q :: localFacts.map Prod.fst)).all fun n =>
      (describe q).test.eval n ||
        localFacts.any fun f => (describe f.1).test.eval n != f.2

theorem fixed_value {fs : Facts} {x y : Expr} {ρ : Assignment}
    (valid : Holds ρ fs) (ok : fixedByCuts fs x y) : x.val ρ = y.val ρ := by
  let q := Expr.op (.cmp .eq) x y
  let facts := fs.filter fun f => decide (axis f.1 = axis q)
  obtain ⟨n,mem,same⟩ := covers_axis (axis q) (q :: facts.map Prod.fst) ρ
  have yes : Guards.truth ρ q := by
    rcases Bool.or_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 n mem) with h | h
    · exact (same q List.mem_cons_self rfl).symm.trans h
    obtain ⟨f,hf,ne⟩ := List.any_eq_true.mp h
    obtain ⟨prior,key⟩ := List.mem_filter.mp hf
    have eq := same f.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
      (of_decide_eq_true key)
    exact (bne_iff_ne.mp ne (eq.trans (valid _ prior))).elim
  simpa [Guards.truth,q,Expr.holds,Expr.val] using yes

def possible (keys : List Expr) (domain : Guards.Test) : Guards.Valuation → Bool :=
  let required := Arithmetic.facts domain
  let allTerms := terms (keys ++ required.map Prod.fst)
  let ts := if allTerms.length ≤ termLimit then allTerms else terms keys
  if ts.length > termLimit || ts.length ≤ 2 then fun _ => true else
    fun v => consistent ts (cell keys domain v)

theorem possible_of {keys : List Expr} {domain : Guards.Test} {v : Guards.Valuation}
    {ρ : Assignment} (valid : domain.eval (Guards.truth ρ))
    (same : ∀ e ∈ keys, v e = Guards.truth ρ e) : possible keys domain v := by
  simp only [possible]
  split <;> split <;> try rfl
  all_goals exact consistent_of _ ρ (holds_cell valid same)

end Fox.Equivalence.Relations
