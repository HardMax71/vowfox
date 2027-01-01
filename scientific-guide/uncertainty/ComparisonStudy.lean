import Fox.Decision.Scalar
import Fox.Decision.Denotation

/- How far can a typed comparison replace predicate binding?
   Use Scalar.binary, the flattened form produced by scalar expansion.
   Both identifiers have already been bound to the same nominal type T. -/
open Fox Fox.Core
namespace ComparisonStudy

def node (line : Nat) (op : Comparison) :=
  Scalar.binary (Scalar.atom line "x") op.symbol (Scalar.atom line "y")

def inputs (x y : Expr) (rest : Env) : Env := ("x",x,"T") :: ("y",y,"T") :: rest
def schema (d : Domain) (m : SchemaSet) : SchemaSet := {m with types := ("T",d) :: m.types}

def orderedKey (d : Domain) (op : Comparison) :=
  d == .key && op != .eq && op != .ne

def direct (line : Nat) (d : Domain) (op : Comparison) (x y : Expr) : Check Guard := do
  ensure (node line op) (!orderedKey d op) "ordered key"
  return .compare op (← Term.read x) (← Term.read y)

-- The single iteration of the operator loop is the only range to reduce.
private theorem bound (m env) (line : Nat) (d : Domain) (op : Comparison) (x y : Expr) :
    expression (schema d m) (inputs x y env) (node line op) = (do
      ensure (node line op) (!orderedKey d op) "ordered key"
      return (.op (.cmp op) x y, "Bool")) := by
  have size (a) : (node line a).parts.size = 3 := rfl
  cases op <;> (conv => lhs; whnf) <;>
    rw [Std.Legacy.Range.forIn_eq_forIn_range',size,
      show List.range' [1:3:2].start [1:3:2].size [1:3:2].step = [1] from rfl, List.forIn_cons] <;>
    cases d <;> rfl

-- Exact equality of results, including errors. No assumption on the two
-- expression trees, the remaining bindings or the bounds of a number.
theorem agrees (m env) (line : Nat) (d : Domain) (op : Comparison) (x y : Expr) :
    (predicate (schema d m) (inputs x y env) (node line op) >>= Guard.read) = direct line d op x y := by
  rw [predicate,bound]
  cases op <;> cases d <;> rfl

-- Two names can have identical bounds. Stripping the names before comparison
-- accepts an expression rejected by the source checker.
private def sameRange : Domain := .number 0 42

#guard match predicate {types := [("Cost",sameRange),("Count",sameRange)]}
    [("x",.var "x","Cost"), ("y",.var "y","Count")] (node 7 .eq) with
  | .error "line 7: type mismatch Cost and Count" => true
  | _ => false
#guard (direct 7 sameRange .eq (.var "x") (.var "y")).toOption ==
  some (.compare .eq (.field "x") (.field "y"))

-- The nominal key restriction takes precedence over a malformed operand.
#guard match direct 9 .key .lt (.truth true) (.num 0) with
  | .error "line 9: ordered key" => true
  | _ => false

#print axioms agrees
end ComparisonStudy
