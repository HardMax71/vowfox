import Lean.Data.Json.Basic
import Init.Data.Rat.Lemmas
import Fox.Decision.Language

namespace Fox.Decimal

/-- A Fox DECIMAL token has a mandatory point and no exponent or sign.
    Reuse the kernel-reducible NAT reader for its digits. JsonNumber keeps
    trailing zeroes in the exponent, which is part of the Fox type. -/
def literal (s : String) : Option Lean.JsonNumber := do
  let cs := s.toList
  let whole := cs.takeWhile Char.isDigit
  let '.' :: fraction := cs.drop whole.length | none
  guard (!whole.isEmpty && !fraction.isEmpty)
  let units ← numeral (String.ofList (whole ++ fraction))
  return ⟨units,fraction.length⟩

/-- Exact interpretation of a signed solver term at a declared scale. -/
def value (scale : Nat) (units : Int) : Rat := (units : Rat) / 10 ^ scale

/-- At every scale the solver interpretation agrees with Lean's own
    exact scientific literal, including 0.10 and 0.30. -/
theorem scientific (s units : Nat) :
    value s units = Rat.ofScientific units true s := by
  rw [value, Rat.ofScientific_true_def, Rat.mkRat_eq_div, Rat.natCast_pow]
  rfl

theorem addition (s : Nat) (x y : Int) :
    value s (x+y) = value s x + value s y := by
  simp only [value, Rat.intCast_add, Rat.div_def, Rat.add_mul]

theorem subtraction (s : Nat) (x y : Int) :
    value s (x-y) = value s x - value s y := by
  simp only [value, Rat.intCast_sub, Rat.div_def, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

theorem multiple (s : Nat) (x n : Int) :
    value s (x*n) = value s x * n := by
  simp only [value, Rat.intCast_mul, Rat.div_def, Rat.mul_assoc]
  rw [Rat.mul_comm (n : Rat)]

theorem ordered (s : Nat) (x y : Int) : value s x < value s y ↔ x < y := by
  have pos : (0 : Rat) < (10 ^ s : Rat)⁻¹ := Rat.inv_pos.mpr (Rat.pow_pos (by decide))
  simp only [value, Rat.div_def, Rat.mul_lt_mul_right pos, Rat.intCast_lt_intCast]

end Fox.Decimal
