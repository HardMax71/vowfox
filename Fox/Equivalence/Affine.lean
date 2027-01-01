import Init.Data.Int.Linear
import Lean.Data.RArray
import Fox.Equivalence.Fractions

namespace Fox.Equivalence.Affine
local instance : BEq Expr := instBEqOfDecidableEq

-- The two sides must share one numbering for opaque terms.
private structure Form where
  atoms : List Expr
  build : List Expr → Int.Internal.Linear.Expr

-- Keep the original atom when no law applies. One residual can cancel
-- even when the whole multiples occur elsewhere in the expression.
private def quotient (op : Operator) (orig x : Expr) (k d : Int) (a : Form) : Form :=
  if op ∈ Operator.rounds ∧ 0 < d ∧ d ∣ k then
    ⟨a.atoms, fun ts => .mulR (a.build ts) (k/d)⟩
  else if 0 < d ∧ 0 < k ∧ op = (.round .down) then
    let r := Fractions.atom x (k%d) d
    ⟨r :: a.atoms, fun ts => .add (.mulR (a.build ts) (k/d)) (.var (ts.idxOf r))⟩
  else if 0 < d ∧ 0 < k ∧ (op = (.round .up) ∨ op = (.round .halfUp) ∧ d = 2) then
    let r := Fractions.atom x (d - k%d) d
    ⟨r :: a.atoms, fun ts => .sub (.mulR (a.build ts) (k/d+1)) (.var (ts.idxOf r))⟩
  else if 0 < d ∧ 0 < k ∧ op = (.round .halfUp) then
    if d % 2 = 1 ∧ 2*(k%d) > d then
      let r := Expr.op op (.op .mul x (.num (d-k%d))) (.num d)
      ⟨r :: a.atoms, fun ts => .sub (.mulR (a.build ts) (k/d+1)) (.var (ts.idxOf r))⟩
    else
      let r := Expr.op op (.op .mul x (.num (k%d))) (.num d)
      ⟨r :: a.atoms, fun ts => .add (.mulR (a.build ts) (k/d)) (.var (ts.idxOf r))⟩
  else
    let e := Expr.op op orig (.num d)
    ⟨[e], fun ts => .var (ts.idxOf e)⟩

private def reduced (op : Operator) (orig x : Expr) (k d : Int) (a : Form) : Form :=
  if op = (.round .halfUp) ∧ 0 < d then
    let g : Int := Int.gcd k d
    quotient op (.op .mul x (.num (k/g))) x (k/g) (d/g) a
  else quotient op orig x k d a

private def factored (op : Operator) (orig x : Expr) (k d : Int) (a : Form) : Form :=
  if k < 0 then
    reduced op orig (.op .mul x (.num (-1))) (-k) d
      ⟨a.atoms,fun ts => .mulR (a.build ts) (-1)⟩
  else reduced op orig x k d a

private def reify : Expr → Form
  | .num n => ⟨[], fun _ => .num n⟩
  | .op .add x y =>
    let a := reify x
    let b := reify y
    ⟨a.atoms ++ b.atoms, fun ts => .add (a.build ts) (b.build ts)⟩
  | .op .sub x y =>
    let a := reify x
    let b := reify y
    ⟨a.atoms ++ b.atoms, fun ts => .sub (a.build ts) (b.build ts)⟩
  | .op .mul (.num n) x =>
    let a := reify x
    ⟨a.atoms, fun ts => .mulL n (a.build ts)⟩
  | .op .mul x (.num n) =>
    let a := reify x
    ⟨a.atoms, fun ts => .mulR (a.build ts) n⟩
  | .op op (.op .mul x (.num k)) (.num d) =>
    factored op (.op .mul x (.num k)) x k d (reify x)
  | .op op (.op .mul (.num k) x) (.num d) =>
    factored op (.op .mul (.num k) x) x k d (reify x)
  | .op op x (.num d) => factored op x x 1 d (reify x)
  | x => ⟨[x], fun ts => .var (ts.idxOf x)⟩

private theorem scaled {op : Operator} {x : Expr} {k d : Int} (ρ : Assignment)
    (h : op ∈ Operator.rounds ∧ 0 < d ∧ d ∣ k) :
    x.val ρ * (k/d) = (Expr.op op (.op .mul x (.num k)) (.num d)).val ρ := by
  obtain ⟨mode,pos,dvd⟩ := h
  have exactScale := round_exact (x.val ρ * (k/d)) pos
  rw [Int.mul_assoc,Int.ediv_mul_cancel_of_dvd dvd] at exactScale
  simp only [Operator.rounds,Core.Rounding.all,List.map,List.mem_cons,List.not_mem_nil,or_false] at mode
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

private theorem quotient_correct (ts : List Expr) (ρ : Assignment) (op : Operator)
    (orig x : Expr) (k d : Int) (a : Form) (value : orig.val ρ = x.val ρ * k)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (quotient op orig x k d a).atoms, t ∈ ts) :
    ((quotient op orig x k d a).build ts).denote (context ts ρ) = (Expr.op op orig (.num d)).val ρ := by
  have asProduct : (Expr.op op orig (.num d)).val ρ =
      (Expr.op op (.op .mul x (.num k)) (.num d)).val ρ :=
    Expr.op_val_congr op value rfl
  unfold quotient at mem ⊢
  split at mem <;> rename_i exactQ
  · rw [ite_eq_left exactQ,asProduct]
    simp only [Int.Internal.Linear.Expr.denote,ih mem]
    exact scaled ρ exactQ
  rw [ite_eq_right exactQ]
  split at mem <;> rename_i down
  · rw [ite_eq_left down,asProduct]
    obtain ⟨pos,hk,rfl⟩ := down
    simp only [List.mem_cons,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote] at mem ⊢
    rw [ih (fun t ht => mem t (.inr ht)),read (mem _ (.inl rfl)) ρ,Fractions.eval _ _ _ pos]
    exact Fractions.remainder _ pos hk (fun h => exactQ ⟨by decide,pos,h⟩)
  rw [ite_eq_right down]
  split at mem <;> rename_i up
  · rw [ite_eq_left up,asProduct]
    obtain ⟨pos,hk,mode⟩ := up
    simp only [List.mem_cons,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote] at mem ⊢
    rw [ih (fun t ht => mem t (.inr ht)),read (mem _ (.inl rfl)) ρ,Fractions.eval _ _ _ pos]
    have hr : 0 < d - k%d := by have := Int.emod_lt_of_pos k pos; omega
    have eq : k + (d - k%d) = (k/d + 1)*d := by
      rw [Int.add_mul,Int.one_mul]
      have := Int.ediv_mul_add_emod k d
      omega
    have law := Fractions.complement (x.val ρ) pos hk hr eq
    rcases mode with rfl | ⟨rfl,rfl⟩
    · exact law
    · exact law.trans (halves _).2.symm
  rw [ite_eq_right up]
  split at mem <;> rename_i near
  · rw [ite_eq_left near,asProduct]
    obtain ⟨pos,hk,rfl⟩ := near
    have whole := Fractions.nearestWhole (x.val ρ) pos hk (fun h => exactQ ⟨by decide,pos,h⟩)
    split at mem <;> rename_i high
    · rw [ite_eq_left high]
      simp only [List.mem_cons,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote] at mem ⊢
      rw [ih (fun t ht => mem t (.inr ht)),read (mem _ (.inl rfl)) ρ, Int.mul_add,Int.mul_one]
      change _ - round_half_up (x.val ρ * (d-k%d)) d = round_half_up (x.val ρ * k) d
      rw [Int.add_sub_assoc,Fractions.nearest _ pos high.1]
      exact whole
    · rw [ite_eq_right high]
      simp only [List.mem_cons,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote] at mem ⊢
      rw [ih (fun t ht => mem t (.inr ht)),read (mem _ (.inl rfl)) ρ]
      exact whole
  · rw [ite_eq_right near]
    exact read (mem _ (by simp)) ρ

private theorem reduced_correct (ts : List Expr) (ρ : Assignment) (op : Operator)
    (orig x : Expr) (k d : Int) (a : Form) (value : orig.val ρ = x.val ρ * k)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (reduced op orig x k d a).atoms, t ∈ ts) :
    ((reduced op orig x k d a).build ts).denote (context ts ρ) = (Expr.op op orig (.num d)).val ρ := by
  by_cases near : op = (.round .halfUp) ∧ 0 < d
  · obtain ⟨rfl,pos⟩ := near
    simp only [reduced,true_and,pos,ite_true] at mem ⊢
    let g : Int := Int.gcd k d
    refine (quotient_correct ts ρ (.round .halfUp) (.op .mul x (.num (k/g))) x (k/g) (d/g) a
      rfl ih mem).trans ?_
    change round_half_up (x.val ρ * (k/g)) (d/g) = round_half_up (orig.val ρ) d
    rw [value]
    exact Fractions.reducedNearest _ _ pos
  · simp only [reduced,ite_eq_right near] at mem ⊢
    exact quotient_correct _ _ _ _ _ _ _ _ value ih mem

private theorem factored_correct (ts : List Expr) (ρ : Assignment) (op : Operator)
    (orig x : Expr) (k d : Int) (a : Form) (value : orig.val ρ = x.val ρ * k)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (factored op orig x k d a).atoms, t ∈ ts) :
    ((factored op orig x k d a).build ts).denote (context ts ρ) = (Expr.op op orig (.num d)).val ρ := by
  by_cases neg : k < 0
  · simp only [factored,ite_eq_left neg] at mem ⊢
    refine reduced_correct ts ρ _ _ _ _ _ _ ?_ (fun h => ?_) mem
    · change orig.val ρ = x.val ρ * (-1) * (-k)
      simp [value,Int.neg_mul,Int.mul_neg]
    · simp only [Int.Internal.Linear.Expr.denote,ih h]
      rfl
  · simp only [factored,ite_eq_right neg] at mem ⊢
    exact reduced_correct _ _ _ _ _ _ _ _ value ih mem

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
  · exact factored_correct ts ρ _ _ _ _ _ _ rfl (by assumption) mem
  · exact factored_correct ts ρ _ _ _ _ _ _ (Int.mul_comm _ _) (by assumption) mem
  · exact factored_correct ts ρ _ _ _ _ _ _ (Int.mul_one _).symm (by assumption) mem
  · exact read (mem _ rfl) ρ

private def linear (x y : Expr) : Bool :=
  let a := reify x
  let b := reify y
  let ts := a.atoms ++ b.atoms
  ((a.build ts).sub (b.build ts)).norm.isValidEq

private theorem linear_sound {x y : Expr} (ok : linear x y) (ρ : Assignment) : x.val ρ = y.val ρ := by
  let ts := (reify x).atoms ++ (reify y).atoms
  have eq := of_eq_true (Int.Internal.Linear.eq_eq_true (context ts ρ)
    ((reify x).build ts) ((reify y).build ts) ok)
  rw [correct ts ρ x (fun _ h => List.mem_append_left _ h),
      correct ts ρ y (fun _ h => List.mem_append_right _ h)] at eq
  exact eq

-- A sum may be divisible even when its individual terms are not.
-- Compare the entire numerator against the proposed exact result.
private def integral (x y : Expr) : Bool :=
  match x with
  | .op op a (.num d) => decide (op ∈ Operator.rounds ∧ 0 < d) && linear a (.op .mul y (.num d))
  | _ => false

private theorem integral_sound {x y : Expr} (ok : integral x y) (ρ : Assignment) :
    x.val ρ = y.val ρ := by
  unfold integral at ok
  split at ok
  · rename_i op a d
    obtain ⟨mode,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem,pos⟩ := of_decide_eq_true mode
    have same := linear_sound eq ρ
    have whole := scaled (x := y) (k := d) (op := op) ρ ⟨mem,pos,Int.dvd_refl d⟩
    rw [Int.ediv_self (Int.ne_of_gt pos),Int.mul_one] at whole
    simp only [Operator.rounds,Core.Rounding.all,List.map,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp only [Expr.val] at same whole ⊢ <;>
      rw [same] <;> exact whole.symm
  · contradiction

-- Compare ratios before rounding by multiplying each side by a
-- positive integer. No rounding operation is distributed over a sum.
private def ratio (x y : Expr) : Bool :=
  match x,y with
  | .op op a (.num d),.op oq b (.num e) =>
    decide (op = oq ∧ op ∈ Operator.rounds ∧ 0 < d ∧ 0 < e) &&
      linear (.op .mul a (.num e)) (.op .mul b (.num d))
  | _,_ => false

private theorem ratio_sound {x y : Expr} (ok : ratio x y) (ρ : Assignment) :
    x.val ρ = y.val ρ := by
  unfold ratio at ok
  split at ok
  · rename_i op a d oq b e
    obtain ⟨mode,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,mem,dp,ep⟩ := of_decide_eq_true mode
    have same : a.val ρ * e = b.val ρ * d := linear_sound eq ρ
    simp only [Operator.rounds,Core.Rounding.all,List.map,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · change round_down _ d = round_down _ e
      rw [← Fractions.cancelDown _ dp ep, same, Int.mul_comm d e, Fractions.cancelDown _ ep dp]
    · change round_up _ d = round_up _ e
      rw [← Fractions.cancelUp _ dp ep, same, Int.mul_comm d e, Fractions.cancelUp _ ep dp]
    · change round_half_up _ d = round_half_up _ e
      rw [← Fractions.cancelNearest _ d ep, same, Int.mul_comm d e, Fractions.cancelNearest _ e dp]
  · contradiction

def equal (x y : Expr) : Bool :=
  linear x y || integral x y || integral y x || ratio x y

theorem sound {x y : Expr} (ok : equal x y) (ρ : Assignment) : x.val ρ = y.val ρ := by
  simp only [equal,Bool.or_eq_true] at ok
  rcases ok with ((h | h) | h) | h
  · exact linear_sound h ρ
  · exact integral_sound h ρ
  · exact (integral_sound h ρ).symm
  · exact ratio_sound h ρ

end Fox.Equivalence.Affine
