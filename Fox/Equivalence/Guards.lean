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
  | .num c => .atom (.op (.cmp .lt) x (.num (c+1)))
  | _ => .neg (.atom (.op (.cmp .lt) y x))

def lower : Expr → Test
  | .truth b => .const b
  | .op .both x y => .both (lower x) (lower y)
  | .op .either x y => .either (lower x) (lower y)
  | .op .neg x _ => .neg (lower x)
  | .op (.cmp .le) x y => cut x y
  | .op (.cmp .gt) x y => .neg (cut x y)
  | .op (.cmp .ge) x y => .neg (.atom (.op (.cmp .lt) x y))
  | .op (.cmp .ne) x y => .neg (.atom (.op (.cmp .eq) x y))
  | e => .atom e

def truth (ρ : Assignment) : Valuation := fun e => e.holds ρ

theorem cut_eval (ρ : Assignment) (x y : Expr) :
    (cut x y).eval (truth ρ) = decide (x.val ρ ≤ y.val ρ) := by
  apply Bool.eq_iff_iff.mpr
  cases y <;> simp [cut, Test.eval, truth, ← Bool.not_eq_true, Expr.holds_iff]
  simp [Expr.val, Int.lt_add_one_iff]

theorem correct (ρ : Assignment) (e : Expr) :
    (lower e).eval (truth ρ) = e.holds ρ := by
  fun_induction lower e <;> first | rfl | simp only [Test.eval, *, cut_eval]
  all_goals apply Bool.eq_iff_iff.mpr <;> simp [truth, ← Bool.not_eq_true, Expr.holds_iff]

end Fox.Equivalence.Guards
