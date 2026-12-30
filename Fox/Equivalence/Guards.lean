import Fox.Application.Prepared

/- Separate Boolean structure from integer predicates. Each leaf in
   the lowered test keeps the truth value of the original expression. -/
namespace Fox.Equivalence.Guards

inductive Test where
  | atom (e : Expr)
  | const (b : Bool)
  | neg (x : Test)
  | both (x y : Test)
  | either (x y : Test)

abbrev Valuation := Expr → Bool

def Test.eval (v : Valuation) : Test → Bool
  | .atom x => v x
  | .const b => b
  | .neg x => !(x.eval v)
  | .both x y => x.eval v && y.eval v
  | .either x y => x.eval v || y.eval v

def Test.atoms : Test → List Expr
  | .atom x => [x]
  | .const _ => []
  | .neg x => x.atoms
  | .both x y | .either x y => x.atoms ++ y.atoms

theorem Test.agree {u v : Valuation} (x : Test) (same : ∀ a ∈ x.atoms, u a = v a) :
    x.eval u = x.eval v := by
  induction x with
  | atom a => exact same a (by simp [atoms])
  | const => rfl
  | neg x ih => simp only [eval,ih same]
  | both x y left right | either x y left right =>
    simp only [eval,left (fun a h => same a (List.mem_append_left _ h)),
      right (fun a h => same a (List.mem_append_right _ h))]

def cut (x y : Expr) : Test :=
  match y with
  | .num c => .atom (.op "<" x (.num (c+1)))
  | _ => .neg (.atom (.op "<" y x))

def lower : Expr → Test
  | .truth b => .const b
  | .op op x y =>
    if op = "and" then .both (lower x) (lower y)
    else if op = "or" then .either (lower x) (lower y)
    else if op = "not" then .neg (lower x)
    else if op = "<=" then cut x y
    else if op = ">" then .neg (cut x y)
    else if op = ">=" then .neg (.atom (.op "<" x y))
    else if op = "!=" then .neg (.atom (.op "==" x y))
    else .atom (.op op x y)
  | e => .atom e

def truth (ρ : Assignment) : Valuation := fun e => e.holds ρ

theorem cut_eval (ρ : Assignment) (x y : Expr) :
    (cut x y).eval (truth ρ) = decide (x.val ρ ≤ y.val ρ) := by
  have lt (a b : Expr) : truth ρ (.op "<" a b) = decide (a.val ρ < b.val ρ) := by
    by_cases h : a.val ρ < b.val ρ <;> simp [truth,Expr.holds,Expr.val,h]
  cases y <;> simp only [cut,Test.eval,lt] <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] <;> try omega
  simp [Expr.val]; omega

theorem correct (ρ : Assignment) (e : Expr) :
    (lower e).eval (truth ρ) = e.holds ρ := by
  induction e with
  | truth b => cases b <;> rfl
  | op op x y hx hy =>
    rw [lower]
    repeat' split
    all_goals first | rfl | subst op
    all_goals simp only [Test.eval,hx,hy,cut_eval]
    all_goals apply Bool.eq_iff_iff.mpr <;> simp [truth,Expr.holds,Expr.val] <;> try omega
  | _ => rfl

end Fox.Equivalence.Guards
