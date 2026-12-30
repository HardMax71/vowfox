import Init.Data.Int.Linear
import Lean.Data.RArray
import Fox.Decision.Denotation

namespace Fox.Equivalence.Affine
local instance : BEq Expr := instBEqOfDecidableEq

-- The two sides must share one numbering for opaque terms.
private structure Form where
  atoms : List Expr
  build : List Expr → Int.Internal.Linear.Expr

-- Use one opaque term per numerator for inexact halves. The linear
-- normaliser can then cancel it even across reordered sums.
private def quotient (op : String) (x : Expr) (d : Int) (a : Form) : Form :=
  if d = 2 ∧ (op = "round_up" ∨ op = "round_half_up") then
    let down := Expr.op "round_down" x (.num 2)
    ⟨down :: a.atoms, fun ts => .sub (a.build ts) (.var (ts.idxOf down))⟩
  else
    let e := Expr.op op x (.num d)
    ⟨[e], fun ts => .var (ts.idxOf e)⟩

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
  | .op op (.op "*" x (.num k)) (.num d) =>
    let a := reify x
    if op ∈ roundings ∧ 0 < d ∧ d ∣ k then
      ⟨a.atoms, fun ts => .mulR (a.build ts) (k/d)⟩
    else quotient op (.op "*" x (.num k)) d ⟨a.atoms, fun ts => .mulR (a.build ts) k⟩
  | .op op x (.num d) => quotient op x d (reify x)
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

private theorem quotient_correct (ts : List Expr) (ρ : Assignment) (op : String)
    (x : Expr) (d : Int) (a : Form)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (quotient op x d a).atoms, t ∈ ts) :
    ((quotient op x d a).build ts).denote (context ts ρ) = (Expr.op op x (.num d)).val ρ := by
  by_cases h : d = 2 ∧ (op = "round_up" ∨ op = "round_half_up")
  · simp only [quotient,ite_eq_left h,List.mem_cons,Int.Internal.Linear.Expr.denote,
      Int.Internal.Linear.Var.denote] at mem ⊢
    obtain ⟨rfl,mode⟩ := h
    rw [ih (fun t ht => mem t (.inr ht)), read (mem _ (.inl rfl)) ρ]
    have eq := halves (x.val ρ)
    rcases mode with rfl | rfl
    · change x.val ρ - round_down (x.val ρ) 2 = round_up (x.val ρ) 2
      omega
    · change x.val ρ - round_down (x.val ρ) 2 = round_half_up (x.val ρ) 2
      omega
  · simp only [quotient,ite_eq_right h,List.mem_singleton] at mem ⊢
    exact read (mem _ rfl) ρ

private theorem correct (ts : List Expr) (ρ : Assignment) (e : Expr)
    (mem : ∀ x ∈ (reify e).atoms, x ∈ ts) :
    ((reify e).build ts).denote (context ts ρ) = e.val ρ := by
  fun_induction reify e <;> try simp only [List.mem_append, List.mem_singleton,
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
  · rename_i ih
    refine quotient_correct ts ρ _ _ _ _ (fun h => ?_) mem
    simp only [Int.Internal.Linear.Expr.denote]
    rw [ih h]
    rfl
  · exact quotient_correct ts ρ _ _ _ _ (by assumption) mem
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
