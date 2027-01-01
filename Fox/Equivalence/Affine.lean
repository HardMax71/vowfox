import Init.Data.Int.Linear
import Lean.Data.RArray
import Fox.Decision.Denotation

namespace Fox.Equivalence.Affine
local instance : BEq Expr := instBEqOfDecidableEq

-- The two sides must share one numbering for opaque terms.
private structure Form where
  atoms : List Expr
  build : List Expr → Int.Internal.Linear.Expr

-- Mathlib splits the rational coefficient into an integer and a
-- canonical fractional part. Only the latter needs an opaque slot.
private def mixed (mode : Core.Rounding) (q : ℚ) (x : Expr) (a : Form) : Form :=
  let f := Int.fract q
  let whole := fun ts => Int.Internal.Linear.Expr.mulR (a.build ts) ⌊q⌋
  if f = 0 then ⟨a.atoms,whole⟩ else
    let r := Expr.op (.round mode) (.op .mul x (.num f.num)) (.num f.den)
    ⟨r :: a.atoms,fun ts => .add (whole ts) (.var (ts.idxOf r))⟩

private def Form.neg (a : Form) : Form :=
  ⟨a.atoms,fun ts => .mulR (a.build ts) (-1)⟩

-- Use a single representative for complementary shares. Reflecting
-- nearest rounding at an even denominator would reverse the tie rule.
private def quotient (mode : Core.Rounding) (q : ℚ) (x : Expr) (a : Form) : Form :=
  match mode with
  | .down => mixed .down q x a
  | .up => (mixed .down (-q) x a).neg
  | .halfUp =>
    if q.den = 2 then (mixed .down (-q) x a).neg
    else if q.den % 2 = 1 ∧ 1 / 2 < Int.fract q then (mixed .halfUp (-q) x a).neg
    else mixed .halfUp q x a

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
  | .op (.round mode) (.op .mul x (.num k)) (.num (.ofNat (d+1))) =>
    quotient mode ((k : ℚ) / (d+1 : ℕ)) x (reify x)
  | .op (.round mode) (.op .mul (.num k) x) (.num (.ofNat (d+1))) =>
    quotient mode ((k : ℚ) / (d+1 : ℕ)) x (reify x)
  | .op (.round mode) x (.num (.ofNat (d+1))) =>
    quotient mode (1 / (d+1 : ℕ)) x (reify x)
  | x => ⟨[x], fun ts => .var (ts.idxOf x)⟩

-- The extra slot permits a constant expression with no variables.
private def context (ts : List Expr) (ρ : Assignment) : Int.Internal.Linear.Context :=
  Lean.RArray.ofFn (n := ts.length + 1) (fun i => (ts[i.val]?.getD default).val ρ) (by omega)

private theorem read {ts : List Expr} {x : Expr} (mem : x ∈ ts) (ρ : Assignment) :
    (context ts ρ).get (ts.idxOf x) = x.val ρ := by
  have lt := List.idxOf_lt_length_iff.mpr mem
  unfold context
  rw [Lean.RArray.get_ofFn _ _ ⟨ts.idxOf x,by omega⟩]
  simp [List.getElem?_eq_getElem lt]

private theorem mixed_correct (ts : List Expr) (ρ : Assignment) (mode : Core.Rounding)
    (q : ℚ) (x : Expr) (a : Form)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (mixed mode q x a).atoms, t ∈ ts) :
    ((mixed mode q x a).build ts).denote (context ts ρ) = mode.apply ((x.val ρ : ℚ) * q) := by
  have splitQ : (x.val ρ : ℚ) * q =
      ↑(x.val ρ * ⌊q⌋) + (x.val ρ : ℚ) * Int.fract q := by
    rw [Int.cast_mul,← mul_add,Int.floor_add_fract]
  rw [splitQ]
  unfold mixed at mem ⊢
  dsimp only at mem ⊢
  split at mem <;> rename_i h
  · rw [ite_eq_left h]
    cases mode <;> simp only [Int.Internal.Linear.Expr.denote,ih mem,Core.Rounding.apply,h,
      mul_zero,add_zero,Int.floor_intCast,Int.ceil_intCast,round_intCast]
  rw [ite_eq_right h]
  simp only [List.mem_cons,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote] at mem ⊢
  rw [ih (fun t ht => mem t (.inr ht)),read (mem _ (.inl rfl)) ρ]
  simp only [Expr.val,Core.Rounding.denote,Int.cast_mul,Int.cast_natCast,mul_div_assoc,Rat.num_div_den]
  rw [← Int.cast_mul]
  cases mode <;> simp only [Core.Rounding.apply,Int.floor_intCast_add,Int.ceil_intCast_add,round_intCast_add]

-- An odd denominator cannot put any integer input exactly on a half.
private theorem reflect (x : ℤ) (q : ℚ) (odd : q.den % 2 = 1) :
    -round ((x : ℚ) * -q) = round ((x : ℚ) * q) := by
  have off : 2 * Int.fract ((x : ℚ) * q) ≠ 1 := by
    intro tie
    obtain ⟨n,h⟩ := (Int.mul_fract_eq_one_iff_exists_int one_lt_two).mp tie
    have eq := congrArg (· * (q.den : ℚ)) h
    simp only [mul_assoc,Rat.mul_den_eq_num,add_mul,one_mul] at eq
    have cast : 2 * (x * q.num) = 2 * (n * (q.den : ℤ)) + q.den := by exact_mod_cast eq
    omega
  rw [mul_neg,round_eq_half_ceil_two_mul off,round_eq_div,mul_neg,Int.floor_neg]
  omega

private theorem halfCeil (x : ℤ) (q : ℚ) (half : q.den = 2) :
    ⌈(x : ℚ) * q⌉ = round ((x : ℚ) * q) := by
  have eq : (x : ℚ) * q = (↑(x * q.num) : ℚ) / ↑(2 : ℕ) := by
    rw [Int.cast_mul,mul_div_assoc,← half,Rat.num_div_den]
  rw [eq,Rat.ceil_intCast_div_natCast,round_eq_div]
  rw [Nat.cast_ofNat,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0),Int.floor_intCast]
  omega

private theorem quotient_correct (ts : List Expr) (ρ : Assignment) (mode : Core.Rounding)
    (q : ℚ) (x : Expr) (a : Form)
    (ih : (∀ t ∈ a.atoms, t ∈ ts) → (a.build ts).denote (context ts ρ) = x.val ρ)
    (mem : ∀ t ∈ (quotient mode q x a).atoms, t ∈ ts) :
    ((quotient mode q x a).build ts).denote (context ts ρ) = mode.apply ((x.val ρ : ℚ) * q) := by
  cases mode with
  | down => exact mixed_correct ts ρ .down q x a ih mem
  | up =>
    simp only [quotient,Form.neg,Int.Internal.Linear.Expr.denote] at mem ⊢
    rw [mixed_correct _ _ _ _ _ _ ih mem]
    simp [Core.Rounding.apply,Int.floor_neg]
  | halfUp =>
    simp only [quotient] at mem ⊢
    split at mem <;> rename_i half
    · rw [ite_eq_left half]
      simp only [Form.neg,Int.Internal.Linear.Expr.denote] at mem ⊢
      rw [mixed_correct _ _ _ _ _ _ ih mem]
      simpa [Core.Rounding.apply,Int.floor_neg] using halfCeil (x.val ρ) q half
    rw [ite_eq_right half]
    split at mem <;> rename_i flip
    · rw [ite_eq_left flip]
      simp only [Form.neg,Int.Internal.Linear.Expr.denote] at mem ⊢
      rw [mixed_correct _ _ _ _ _ _ ih mem,mul_neg_one]
      exact reflect _ _ flip.1
    · rw [ite_eq_right flip]
      exact mixed_correct _ _ _ _ _ _ ih mem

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
  · rw [quotient_correct ts ρ _ _ _ _ (by assumption) mem]
    simp [Expr.val,Core.Rounding.denote,mul_div_assoc]
  · rw [quotient_correct ts ρ _ _ _ _ (by assumption) mem]
    simp [Expr.val,Core.Rounding.denote,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  · rw [quotient_correct ts ρ _ _ _ _ (by assumption) mem]
    simp [Expr.val,Core.Rounding.denote,div_eq_mul_inv]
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
  | .op (.round _) a (.num d) => decide (0 < d) && linear a (.op .mul y (.num d))
  | _ => false

private theorem integral_sound {x y : Expr} (ok : integral x y) (ρ : Assignment) :
    x.val ρ = y.val ρ := by
  unfold integral at ok
  split at ok
  · rename_i mode a d
    obtain ⟨pos,eq⟩ := Bool.and_eq_true_iff.mp ok
    have nonzero : (d : ℚ) ≠ 0 := by exact_mod_cast (of_decide_eq_true pos).ne'
    have same : a.val ρ = y.val ρ * d := linear_sound eq ρ
    cases mode <;> simp [Expr.val,Core.Rounding.denote,Core.Rounding.apply,same,nonzero]
  · contradiction

-- Compare the ratios before applying the same rounding operation.
private def ratio (x y : Expr) : Bool :=
  match x,y with
  | .op (.round p) a (.num d),.op (.round q) b (.num e) =>
    decide (p = q ∧ 0 < d ∧ 0 < e) && linear (.op .mul a (.num e)) (.op .mul b (.num d))
  | _,_ => false

private theorem ratio_sound {x y : Expr} (ok : ratio x y) (ρ : Assignment) :
    x.val ρ = y.val ρ := by
  unfold ratio at ok
  split at ok
  · rename_i p a d q b e
    obtain ⟨mode,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,dp,ep⟩ := of_decide_eq_true mode
    have same : a.val ρ * e = b.val ρ * d := linear_sound eq ρ
    apply congrArg (fun r : ℚ => p.apply r)
    apply (div_eq_div_iff (by exact_mod_cast dp.ne') (by exact_mod_cast ep.ne')).mpr
    exact_mod_cast same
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
