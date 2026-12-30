import Init.Data.Int.Linear
import Lean.Data.RArray
import Fox.Decision.Denotation

namespace Fox.Equivalence.Affine
local instance : BEq Expr := instBEqOfDecidableEq

-- The two sides must share one numbering. A choice, inexact rounding
-- or other opaque term can cancel only against the same expression.
private structure Form where
  atoms : List Expr
  build : List Expr → Int.Internal.Linear.Expr

private def reify : Expr → Form
  | .num n => ⟨[], fun _ => .num n⟩
  | .op "+" x y =>
    let a := reify x
    let b := reify y
    ⟨a.atoms ++ b.atoms, fun ts => .add (a.build ts) (b.build ts)⟩
  | .op "-" x y =>
    let a := reify x
    let b := reify y
    ⟨a.atoms ++ b.atoms, fun ts => .sub (a.build ts) (b.build ts)⟩
  | .op "*" (.num n) x =>
    let a := reify x
    ⟨a.atoms, fun ts => .mulL n (a.build ts)⟩
  | .op "*" x (.num n) =>
    let a := reify x
    ⟨a.atoms, fun ts => .mulR (a.build ts) n⟩
  | e@(.op op (.op "*" x (.num k)) (.num d)) =>
    if op ∈ roundings ∧ 0 < d ∧ d ∣ k then
      let a := reify x
      ⟨a.atoms, fun ts => .mulR (a.build ts) (k/d)⟩
    else ⟨[e], fun ts => .var (ts.idxOf e)⟩
  | x => ⟨[x], fun ts => .var (ts.idxOf x)⟩

private theorem scaled {op : String} {x : Expr} {k d : Int} (ρ : Assignment)
    (h : op ∈ roundings ∧ 0 < d ∧ d ∣ k) :
    x.val ρ * (k/d) = (Expr.op op (.op "*" x (.num k)) (.num d)).val ρ := by
  obtain ⟨mode,pos,dvd⟩ := h
  have exactScale := round_exact (x.val ρ * (k/d)) pos
  rw [Int.mul_assoc,Int.ediv_mul_cancel_of_dvd dvd] at exactScale
  simp only [roundings,List.mem_cons,List.not_mem_nil,or_false] at mode
  rcases mode with rfl | rfl | rfl
  · exact exactScale.1.symm
  · exact exactScale.2.1.symm
  · exact exactScale.2.2.symm

-- The extra slot permits a constant expression with no variables.
private def context (ts : List Expr) (ρ : Assignment) : Int.Internal.Linear.Context :=
  Lean.RArray.ofFn (n := ts.length + 1) (fun i => (ts[i.val]?.getD default).val ρ) (by omega)

private theorem read {ts : List Expr} {x : Expr} (mem : x ∈ ts) (ρ : Assignment) :
    (context ts ρ).get (ts.idxOf x) = x.val ρ := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  unfold context
  rw [Lean.RArray.get_ofFn _ _ ⟨ts.idxOf x,by omega⟩]
  simp [List.getElem?_eq_getElem lt]

private theorem correct (ts : List Expr) (ρ : Assignment) (e : Expr)
    (mem : ∀ x ∈ (reify e).atoms, x ∈ ts) :
    ((reify e).build ts).denote (context ts ρ) = e.val ρ := by
  fun_induction reify e <;> simp only [List.mem_append, List.mem_singleton,
    Int.Internal.Linear.Expr.denote, Int.Internal.Linear.Var.denote] at *
  · rfl
  · rename_i a b
    rw [a (fun x h => mem x (.inl h)), b (fun x h => mem x (.inr h))]
    rfl
  · rename_i a b
    rw [a (fun x h => mem x (.inl h)), b (fun x h => mem x (.inr h))]
    rfl
  · rename_i a
    rw [a mem]
    rfl
  · rename_i a
    rw [a mem]
    rfl
  · rename_i a
    rw [a mem]
    exact scaled ρ (by assumption)
  · exact read (mem _ rfl) ρ
  · exact read (mem _ rfl) ρ

def equal (x y : Expr) : Bool :=
  let a := reify x
  let b := reify y
  let ts := a.atoms ++ b.atoms
  ((a.build ts).sub (b.build ts)).norm.isValidEq

theorem sound {x y : Expr} (ok : equal x y) (ρ : Assignment) : x.val ρ = y.val ρ := by
  let ts := (reify x).atoms ++ (reify y).atoms
  have eq := of_eq_true (Int.Internal.Linear.eq_eq_true (context ts ρ)
    ((reify x).build ts) ((reify y).build ts) ok)
  rw [correct ts ρ x (fun _ h => List.mem_append_left _ h),
      correct ts ρ y (fun _ h => List.mem_append_right _ h)] at eq
  exact eq

end Fox.Equivalence.Affine
