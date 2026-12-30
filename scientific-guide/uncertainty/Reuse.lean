import Init.Grind.Ring.CommSolver
import Fox.Equivalence.Outputs

-- These probes run with the pinned toolchain, outside the CLI.
namespace Reuse
open Lean.Grind.CommRing

-- A library alternative if the term language ever admits arbitrary products.
-- Both expressions must already use the same numbering of variables.
def polynomial (a b : Expr) := a.toPoly == b.toPoly

theorem polynomial_sound {a b : Expr} (ok : polynomial a b) (ctx : Context Int) :
    a.denote ctx = b.denote ctx := by
  have eq : a.toPoly = b.toPoly := eq_of_beq ok
  rw [← Expr.denote_toPoly ctx a, ← Expr.denote_toPoly ctx b, eq]

private def x := Expr.var 0
private def y := Expr.var 1
#guard polynomial (.mul (.add x y) (.sub x y)) (.sub (.mul x x) (.mul y y))
#guard !polynomial (.mul (.add x y) (.sub x y)) (.sub (.mul x x) (.mul x y))

-- A formula for a fixed divisor is easy to prove. Recognising a pair
-- of related terms in two loaded policies is a separate obligation.
theorem halves (x : Int) : Fox.round_down x 2 + Fox.round_up x 2 = x := by
  unfold Fox.round_down Fox.round_up
  split <;> omega

#guard Fox.round_down 3 2 + Fox.round_down 3 2 == 2
#guard Fox.round_down (-3) 2 + Fox.round_down (-3) 2 == -2

end Reuse
