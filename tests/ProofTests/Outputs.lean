import Fox.Certificate.Simplify
import Fox.Equivalence.Symbolic

open Fox Fox.Equivalence Fox.Equivalence.Symbolic

-- Reduce the arithmetic around a symbolic operator without splitting on its name.
example (ρ : Assignment) (k : String) (u v : Expr) (h : (Expr.op k u v).val ρ = 7) :
    (Expr.op "+" (.op k u v) (.num 2)).val ρ = 9 := by
  fox_normalize
  guard_target =ₛ (Expr.op k u v).val ρ + 2 = 9
  omega

-- Only 1 is true. A negative odd amount distinguishes truncation from floor division.
#guard (Expr.choose (.num 2) (.num 0) (.op "round_down" (.num (-3)) (.num 2))).val [] == -1

private def x := Expr.var "event_amount"
private def y := Expr.var "state_amount"
private def z := Expr.var "state_limit"
private def plus := Expr.op "+"
private def sub := Expr.op "-"
private def mul := Expr.op "*"
private def scale (n : Int) := mul x (.num n)
private def half := Expr.op "round_down" x (.num 2)
private def up := Expr.op "round_up" x (.num 2)
private def nearest := Expr.op "round_half_up" x (.num 2)

-- Constants have no variables. Opaque terms and field names must share
-- an index across the two sides, even in a different order.
#guard Affine.equal (sub (.num (2^120)) (.num 5)) (.num (2^120-5))
#guard Affine.equal (plus x (plus y half)) (plus half (plus y x))
#guard Affine.equal (plus (scale 3) (mul (.num (-2)) x)) x
#guard Affine.equal (sub half half) (.num 0)
#guard !Affine.equal (sub half (Expr.op "round_up" x (.num 2))) (.num 0)
#guard !Affine.equal (plus x (.num 1)) (plus y (.num 1))
#guard !Affine.equal (plus x (.num 1)) x
#guard !Affine.equal (mul x y) (mul y x)
#guard !Affine.equal (mul half (.num 2)) x
#guard Affine.equal (plus half up) x
#guard Affine.equal (plus nearest (plus y half)) (plus x y)
#guard Affine.equal (sub x half) up
#guard Affine.equal (plus (.op "round_up" (scale 3) (.num 2))
  (.op "round_down" (scale 3) (.num 2))) (scale 3)
#guard !Affine.equal (plus half half) x
#guard !Affine.equal (plus up up) x
#guard !Affine.equal (plus half (.op "round_up" y (.num 2))) x
#guard !Affine.equal (plus half (.op "round_up" x (.num 3))) x
-- Cross-multiply a signed affine numerator before applying the same
-- rounding. At a tie, changing the mode or splitting the charge matters.
private def quotient (op : String) (num : Expr) (den : Int) := Expr.op op num (.num den)
private def doubled := sub (plus x x) (mul y (.num 2))
#guard roundings.all fun op => Affine.equal (quotient op doubled 2) (sub x y)
#guard roundings.all fun op => Affine.equal (sub x y) (quotient op doubled 2)
#guard roundings.all fun op =>
  Affine.equal (quotient op doubled 4) (quotient op (sub x y) 2)
#guard !Affine.equal (quotient "round_half_up" doubled 4) (quotient "round_down" (sub x y) 2)
#guard !Affine.equal (quotient "round_up" doubled 4) (quotient "round_up" (sub x y) 3)
#guard !Affine.equal (quotient "round_down" doubled 0) (sub x y)
#guard !Affine.equal (quotient "round_down" doubled (-2)) (sub y x)
#guard !Affine.equal (quotient "round_down" (plus x y) 2)
  (plus half (quotient "round_down" y 2))
private def fraction (mode : String) (k d : Int) := Expr.op mode (scale k) (.num d)
#guard Affine.equal (plus (.op "round_up" x (.num 3)) (fraction "round_down" 4 6)) x
#guard Affine.equal (plus (fraction "round_up" 7 3) (fraction "round_down" 2 3)) (scale 3)
#guard Affine.equal (plus (fraction "round_half_up" 2 5) (fraction "round_half_up" 3 5)) x
#guard Affine.equal (plus (fraction "round_up" (-2) 5) (fraction "round_down" (-3) 5)) (scale (-1))
#guard Affine.equal (plus (fraction "round_half_up" 2 6) (fraction "round_half_up" 4 6)) x
#guard Affine.equal (plus (fraction "round_half_up" 10 6) (fraction "round_half_up" 7 21)) (scale 2)
#guard Affine.equal (fraction "round_half_up" 2 8) (.op "round_half_up" x (.num 4))
#guard Affine.equal (fraction "round_half_up" 6 12) up
#guard !Affine.equal (plus (fraction "round_half_up" 2 8) (fraction "round_half_up" 6 8)) x
#guard !Affine.equal (plus (fraction "round_half_up" 1 4) (fraction "round_half_up" 3 4)) x
#guard !Affine.equal (plus (fraction "round_up" 1 3) (fraction "round_down" 3 5)) x
#guard !Affine.equal (.op "round_down" (scale 3) (.num 2)) x
#guard !Affine.equal (.op "round_down" (scale 0) (.num 0)) x
#guard !Affine.equal (.op "round_up" (scale 2) (.num (-2))) (scale (-1))
#guard roundings.all fun op => Affine.equal (.op op (scale (-12)) (.num 4)) (scale (-3))

private def save (v : Expr) : Record := ⟨"Open",[("amount",v)]⟩
private def pay (v : Expr) : Record := ⟨"Pay",[("amount",v)]⟩
private def offer (v : Expr) (ws : List Record := []) (when' : Expr := .yes) : Arms :=
  [(when',.commit (save v) ws)]
private def tied := Expr.op "==" x y
private def le := Expr.op "<="

-- Prove equalities within a guard cell or domain. A neighbouring cell,
-- or a bound in just one disjunct, cannot borrow those facts.
#guard compareArms (offer x [] tied) (offer y [] tied)
#guard !compareArms (offer x [] tied.not') (offer y [] tied.not')
#guard compareArms (offer x) (offer y) ((le x z).conj ((le z y).conj (le y x)))
#guard !compareArms (offer x) (offer y) ((le x z).conj (le z y))
#guard !compareArms (offer x) (offer y) (tied.disj (le z y))
#guard compareArms (offer (plus x (.num 4))) (offer y) (.op "==" x (sub y (.num 4)))
#guard !compareArms (offer x) (offer (.num 1)) (le (.num 1) x)
#guard compareArms (offer x) (offer (.num 1)) ((le (.num 1) x).conj (le x (.num 1)))

private def same := sub (scale 3) (scale 2)
private def base := offer x [pay x,pay y,pay y]
#guard compareArms base (offer same [pay same,pay y,pay y])
#guard !compareArms base (offer same [pay y,pay same,pay y])
#guard !compareArms base (offer same [pay same,pay y])
#guard !compareArms base (offer same [pay same,save y,pay y])
#guard !compareArms base (offer same [pay same,pay y,pay (plus y (.num 1))])
#guard !compareArms (offer x) (offer same ++ offer same)
#guard !compareArms (offer x) [(.yes,.commit (pay same) [])]
#guard !compareArms (offer x) [(.yes,.commit ⟨"Open",[("total",same)]⟩ [])]
#guard !compareArms (offer x) [(.yes,.reject "Open")]
#guard !compareArms [(.yes,.reject "Low")] [(.yes,.reject "High")]

def main : IO Unit := do
  -- Cross-check executable arithmetic against the evaluator on signed
  -- inputs on both sides of zero in all three rounding modes.
  for i in [0:65] do
    let ρ := [("event_amount",(i : Int) - 32)]
    for other in [up,nearest] do
      unless (plus half other).val ρ == x.val ρ do throw <| IO.userError "incorrect split"
    unless ((plus half half).val ρ == x.val ρ) == (i % 2 == 0) do
      throw <| IO.userError "wrong odd split"
  for d in [1:10] do
    for k in [-7,-2,-1,0,1,2,7] do
      for mode in roundings do
        let lhs := Expr.op mode (scale (k*d)) (.num d)
        let rhs := scale k
        unless Affine.equal lhs rhs do throw <| IO.userError "missed exact quotient"
        for i in [0:65] do
          let ρ := [("event_amount",(i : Int) - 32)]
          unless lhs.val ρ == rhs.val ρ do throw <| IO.userError "incorrect scaled output"
  for d in [2:18] do
    for k in [1:d] do
      let a := (k : Int)
      let b := (d : Int) - a
      let total := plus (fraction "round_up" a d) (fraction "round_down" (3*b) (3*d))
      let near := plus (fraction "round_half_up" a d) (fraction "round_half_up" b d)
      let normalized := (d / Nat.gcd k d) % 2 == 1
      let rescaled := plus (fraction "round_half_up" (2*a) (2*d)) (fraction "round_half_up" (3*b) (3*d))
      unless Affine.equal total x && Affine.equal near rescaled &&
          Affine.equal near x == normalized do
        throw <| IO.userError "missed complementary ratio"
      for i in [0:65] do
        let ρ := [("event_amount",(i : Int) - 32)]
        unless total.val ρ == x.val ρ && near.val ρ == rescaled.val ρ &&
            (!normalized || near.val ρ == x.val ρ) do
          throw <| IO.userError "incorrect complementary ratio"
  let ties := plus (fraction "round_half_up" 1 4) (fraction "round_half_up" 3 4)
  unless ties.val [("event_amount",2)] == 3 do throw <| IO.userError "lost tie counterexample"
  IO.println "Signed ratios, local equalities and ordered outputs agree"
