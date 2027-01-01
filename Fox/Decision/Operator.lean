module
public import Mathlib.Data.Rat.Floor

@[expose] public section
namespace Fox

namespace Core

inductive Rounding where
  | down | up | halfUp
  deriving Inhabited, Repr, DecidableEq, Hashable, Ord

def Rounding.apply (q : ℚ) : Rounding → ℤ
  | .down => ⌊q⌋ | .up => ⌈q⌉ | .halfUp => round q

def Rounding.denote (x d : Int) (mode : Rounding) : Int := mode.apply ((x : ℚ) / d)

def Rounding.symbol : Rounding → String
  | .down => "round_down" | .up => "round_up" | .halfUp => "round_half_up"

def Rounding.all : List Rounding := [.down, .up, .halfUp]

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving Inhabited, Repr, DecidableEq, Hashable, Ord

@[simp] def Comparison.denote (x y : Int) : Comparison → Prop
  | .eq => x = y | .ne => x ≠ y | .lt => x < y
  | .le => x ≤ y | .gt => x > y | .ge => x ≥ y

def Comparison.symbol : Comparison → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Comparison.requiresOrder : Comparison → Bool
  | .eq | .ne => false
  | _ => true

def Comparison.read (s : String) : Except String Comparison := do
  let ops : List Comparison := [.eq, .ne, .lt, .le, .gt, .ge]
  let some op := ops.find? (·.symbol == s) | throw s!"expected a comparison, found {s}"
  return op

-- Execute the same proposition used in Guard.denote.
instance (a b op) : Decidable (Comparison.denote a b op) := by
  cases op <;> unfold Comparison.denote <;> infer_instance

end Core

-- Source names used in the printed Lean applications.
abbrev round_down (x d : Int) := Core.Rounding.down.denote x d
abbrev round_up (x d : Int) := Core.Rounding.up.denote x d
abbrev round_half_up (x d : Int) := Core.Rounding.halfUp.denote x d

def roundings := Core.Rounding.all.map Core.Rounding.symbol

-- Source spellings are confined to reading and rendering.
inductive Operator where
  | add | sub | mul | round (mode : Core.Rounding)
  | cmp (rel : Core.Comparison) | both | either | neg
  deriving Inhabited, DecidableEq, Hashable, Repr, Ord

def Operator.rounds : List Operator := Core.Rounding.all.map Operator.round

instance : ToString Operator where
  toString
    | .add => "+" | .sub => "-" | .mul => "*" | .round m => m.symbol
    | .cmp c => c.symbol | .both => "and" | .either => "or" | .neg => "not"

end Fox
