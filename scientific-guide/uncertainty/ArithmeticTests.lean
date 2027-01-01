import Fox.Equivalence.Symbolic

/- Check both the logical rule and the accounting used by the CLI.
   All comparisons use the compiled evaluator's integer semantics. -/
namespace ArithmeticTests
open Fox Fox.Equivalence Fox.Equivalence.Symbolic

#check Arithmetic.correct
#check Arithmetic.point
#check Arithmetic.required
#check Arithmetic.covers
#check Arithmetic.product_size
#check Relations.possible_of
#check Symbolic.decisions

private def x := Expr.var "event_amount"
private def y := Expr.var "state_amount"
private def test (e : Expr) : Arms :=
  [(e,.reject "Small"),(e.not',.reject "Large")]
private def lt (v : Expr) (n : Int) := Expr.op (.cmp .lt) v (.num n)
private def eq (v : Expr) (n : Int) := Expr.op (.cmp .eq) v (.num n)
private def splitAt (n : Int) := Expr.disj (lt x (n-1)) (eq x (n-1))

#guard counts (test (lt x 5000)) (test (splitAt 5000)) == (8,3)
#guard compareArms (test (lt x 5000)) (test (splitAt 5000))
#guard !compareArms (test (lt x 5000)) (test (splitAt 5001))
#guard compareArms (test (lt x (-8))) (test (splitAt (-8)))
#guard compareArms (test (lt x (2^95))) (test (splitAt (2^95)))
#guard compareArms (test (lt x 5000)) (test (lt (.op .add (.num 73) x) 5073))
#guard compareArms (test (lt x 5000)) (test (lt (.op .sub x (.num 12)) 4988))
#guard compareArms (test (lt x 2)) (test (.op (.cmp .le) x (.num 1)))
#guard compareArms (test (lt x 0)) (test (.op (.cmp .gt) (.num 0) x))
#guard compareArms (test (.op (.cmp .lt) x y))
  (test (.op (.cmp .le) (.op .add x (.num 1)) y))
#guard compareArms (test (.op (.cmp .lt) x y))
  (test (.op .both (.op (.cmp .le) x y) (.op (.cmp .ne) y x)))
#guard !compareArms (test (.op (.cmp .lt) x y)) (test (.op (.cmp .le) x y))
#guard !compareArms (test (lt x 7)) (test (lt y 7))
#guard compareArms (test (.op (.cmp .eq) x x)) (test .yes)
#guard compareArms (test (.op (.cmp .eq) x y)) (test (.op (.cmp .eq) y x))
#guard counts (test (eq x 5)) (test (eq x 6)) == (4,3)

-- Only bounds that the common route requires may rule out a cell.
private def within := (Domain.number 1 50000).bounds x
#guard compareArms (test (lt x 1)) (test .no) within
#guard compareArms (test (lt x 50001)) (test .yes) within
#guard !compareArms (test (lt x 50000)) (test .yes) within
#guard !compareArms (test (lt y 1)) (test .no) within
#guard !compareArms (test (lt x 1)) (test .no) (.op .either within (eq x 0))
#guard !compareArms (test (lt x 1)) (test .no)
#guard !compareArms (test (lt x 1)) (test .no) (.op .both within (lt x 1))

-- A cycle of comparisons can contradict itself even though each pair
-- of neighbouring inequalities has a solution.
private def z := Expr.var "state_total"
private def cycle (last : Expr) :=
  test (.op .both (.op (.cmp .lt) x y) (.op .both (.op (.cmp .lt) y z) last))
#guard compareArms (cycle (.op (.cmp .le) z x)) (test .no)
#guard !compareArms (cycle (.op (.cmp .le) z (.op .add x (.num 2)))) (test .no)
private def tied := Expr.op .both (.op (.cmp .le) x z) (.op (.cmp .le) z y)
private def between := Expr.op .both tied (.op (.cmp .le) y x)
#guard compareArms (test (.op (.cmp .ne) x y)) (test .no) between
#guard !compareArms (test (.op (.cmp .ne) x y)) (test .no) tied
#guard compareArms (test (.op (.cmp .lt) x y)) (test .no)
  (.op .both (.op (.cmp .ge) x (.num 40000)) (.op (.cmp .le) y (.num 20000)))
#guard !compareArms (test (.op (.cmp .lt) x y)) (test .no)
  (.op .both (.op (.cmp .ge) x (.num 19999)) (.op (.cmp .le) y (.num 20000)))

-- No relationship between different opaque terms is assumed. The
-- compiler can use the order of two cuts on the very same term.
private def square := Expr.op .mul x x
#guard compareArms (test (lt square 12)) (test (.op .both (lt square 12) (lt square 40)))
#guard !compareArms (test (lt square 0)) (test .no)
#guard !compareArms (test (.op .both (lt x 3) (lt y 5))) (test (lt x 3))

private def many (n : Nat) (f : Nat → Expr) : Arms :=
  test (Expr.someOf ((List.range n).map f))
private def ordered (i : Nat) := lt x (i+1)
private def independent (i : Nat) := lt (.var (toString i)) 1
#guard counts (many 32 ordered) (test (lt x 32)) == (2^32,33)
#guard compareArms (many 32 ordered) (test (lt x 32))
#guard !compareArms (many 33 ordered) (test (lt x 33))
#guard compareArms (many 33 ordered) (many 33 ordered)
#guard compareArms (many 10 independent)
  (test (Expr.someOf ((List.range 10).reverse.map independent)))
#guard counts (many 11 independent) (test .no) == (2048,2048)
#guard !compareArms (many 11 independent)
  (test (Expr.someOf ((List.range 11).reverse.map independent)))

end ArithmeticTests
