import Fox.Decision.Language

namespace Fox

abbrev Assignment := Table Int

namespace Expr

def Holds (x : Expr) (ρ : Assignment) : Prop := x.val ρ = 1

theorem holds_iff (x : Expr) (ρ : Assignment) : x.holds ρ ↔ x.Holds ρ := beq_iff_eq

-- Substitution and history proofs can compare operands before the operator is known.
theorem op_val_congr {ρ σ : Assignment} (k : String) {x y u v : Expr}
    (hx : val ρ x = val σ u) (hy : val ρ y = val σ v) :
    val ρ (.op k x y) = val σ (.op k u v) := by
  rw [val.eq_def, val.eq_def σ]
  split <;> simp_all

@[simp] theorem yes_holds (ρ) : yes.Holds ρ := by rfl
@[simp] theorem no_fails (ρ) : ¬no.Holds ρ := by simp [no, Holds, val]

@[simp] theorem and_holds (x y : Expr) (ρ) :
    (op "and" x y).Holds ρ ↔ x.Holds ρ ∧ y.Holds ρ := by
  simp [Holds, val]
@[simp] theorem or_holds (x y : Expr) (ρ) :
    (op "or" x y).Holds ρ ↔ x.Holds ρ ∨ y.Holds ρ := by
  simp [Holds, val, -not_or]
@[simp] theorem neg_holds (x y : Expr) (ρ) :
    (op "not" x y).Holds ρ ↔ ¬x.Holds ρ := by
  simp [Holds, val]
@[simp] theorem not_holds (x : Expr) (ρ) : x.not'.Holds ρ ↔ ¬x.Holds ρ := neg_holds ..

@[simp] theorem conj_holds (x y : Expr) (ρ) :
    (conj x y).Holds ρ ↔ x.Holds ρ ∧ y.Holds ρ := by
  unfold conj
  split <;> try simp_all
  split <;> try simp_all

@[simp] theorem disj_holds (x y : Expr) (ρ) :
    (disj x y).Holds ρ ↔ x.Holds ρ ∨ y.Holds ρ := by
  unfold disj
  split <;> try simp_all
  split <;> try simp_all

@[simp] theorem someOf_holds (xs : List Expr) (ρ) :
    (someOf xs).Holds ρ ↔ ∃ x ∈ xs, x.Holds ρ := by
  induction xs with
  | nil => simp [someOf]
  | cons x xs ih => change (disj x (someOf xs)).Holds ρ ↔ _; simp [ih]

@[simp] theorem every_holds (xs : List Expr) (ρ) :
    (every xs).Holds ρ ↔ ∀ x ∈ xs, x.Holds ρ := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih => change (conj x (every xs)).Holds ρ ↔ _; simp [ih]

end Expr

@[simp] theorem truth_iff (b : Bool) (ρ) : (Expr.truth b).Holds ρ ↔ b = true := by
  simp [Expr.Holds, Expr.val]

def Record.evaluate (r : Record) (env : Assignment) : Record :=
  {r with fields := r.fields.map fun (k,v) => (k,.num (v.val env))}

def evaluateAnswer (ρ : Assignment) : Answer → Answer
  | .reject c => .reject c
  | .commit t ws => .commit (t.evaluate ρ) (ws.map (·.evaluate ρ))

structure Rule where
  line : Nat
  enabled : Expr
  result : Answer
  deriving Inhabited, Repr, DecidableEq

def Rule.denote (ρ : Assignment) (r : Rule) : Arm Answer :=
  ⟨r.enabled.Holds ρ, evaluateAnswer ρ r.result⟩

namespace Core
/- The input to normalization has resolved field names and checked nominal
   types. Quantities, guards and actions inhabit separate syntactic sorts. -/
inductive Rounding where
  | down | up | halfUp
  deriving Inhabited, Repr, DecidableEq

def Rounding.denote (x d : Int) : Rounding → Int
  | .down => round_down x d | .up => round_up x d | .halfUp => round_half_up x d

def Rounding.symbol : Rounding → String
  | .down => "round_down" | .up => "round_up" | .halfUp => "round_half_up"

inductive Term where
  | literal (i : Int)
  | field (name : String)
  | add (a b : Term)
  | sub (a b : Term)
  | select (test : Expr) (x y : Term)
  | scale (a : Term) (factor : Nat)
  | round (mode : Rounding) (a : Term) (divisor : Nat)
  deriving Inhabited, Repr, DecidableEq

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving Inhabited, Repr, DecidableEq

inductive Guard where
  | truth (b : Bool)
  | compare (op : Comparison) (a b : Term)
  | both (a b : Guard)
  | either (a b : Guard)
  | neg (a : Guard)
  deriving Inhabited, Repr, DecidableEq

def Term.denote (ρ : Assignment) : Term → Int
  | .literal i => i
  | .field name => (ρ.lookup name).getD 0
  | .add a b => a.denote ρ + b.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .select p x y => if p.val ρ == 1 then x.denote ρ else y.denote ρ
  | .scale a n => a.denote ρ * n
  | .round mode a d => mode.denote (a.denote ρ) d

def Term.compile : Term → Expr
  | .literal i => .num i
  | .field name => .var name
  | .add a b => .op "+" a.compile b.compile
  | .sub a b => .op "-" a.compile b.compile
  | .select p x y => .choose p x.compile y.compile
  | .scale a n => .op "*" a.compile (.num n)
  | .round mode a d => .op mode.symbol a.compile (.num d)

theorem Term.correct (t : Term) (ρ : Assignment) :
    t.compile.val ρ = t.denote ρ := by
  induction t with
  | round mode => cases mode <;> simp_all [compile, Expr.val, denote, Rounding.symbol, Rounding.denote]
  | _ => simp_all [compile, Expr.val, denote]

def Comparison.denote (x y : Int) : Comparison → Prop
  | .eq => x = y | .ne => x ≠ y | .lt => x < y
  | .le => x ≤ y | .gt => x > y | .ge => x ≥ y

def Comparison.symbol : Comparison → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

theorem Comparison.correct (op : Comparison) (ρ : Assignment) (x y : Expr) :
    (Expr.op op.symbol x y).Holds ρ ↔ op.denote (x.val ρ) (y.val ρ) := by
  cases op <;> simp [symbol, denote, Expr.Holds, Expr.val]

def Guard.denote (ρ : Assignment) : Guard → Prop
  | .truth b => b = true
  | .compare op a b => op.denote (a.denote ρ) (b.denote ρ)
  | .both a b => a.denote ρ ∧ b.denote ρ
  | .either a b => a.denote ρ ∨ b.denote ρ
  | .neg a => ¬a.denote ρ

def Guard.compile : Guard → Expr
  | .truth b => .truth b
  | .compare op a b => .op op.symbol a.compile b.compile
  | .both a b => .op "and" a.compile b.compile
  | .either a b => .op "or" a.compile b.compile
  | .neg a => a.compile.not'

@[simp] theorem Guard.correct (g : Guard) (ρ : Assignment) :
    g.compile.Holds ρ ↔ g.denote ρ := by
  induction g with
  | truth b => exact truth_iff b ρ
  | compare op a b => simp only [compile, denote, Comparison.correct, Term.correct]
  | _ => simp_all [compile, denote]

structure Template where
  tag : String
  fields : Table Term
  deriving Inhabited, Repr, DecidableEq

def Template.denote (ρ : Assignment) (t : Template) : Record :=
  ⟨t.tag, t.fields.map (fun (k,v) => (k,.num (v.denote ρ)))⟩

def Template.compile (t : Template) : Record :=
  ⟨t.tag, t.fields.map (fun (k,v) => (k,v.compile))⟩

@[simp] theorem Template.correct (t : Template) (ρ : Assignment) :
    t.compile.evaluate ρ = t.denote ρ := by
  simp [compile, Record.evaluate, denote, List.map_map, Function.comp_def, Term.correct]

abbrev Action := Result Template Template

def denoteAction (ρ : Assignment) : Action → Answer
  | .reject c => .reject c
  | .commit t ws => .commit (t.denote ρ) (ws.map (Template.denote ρ))

def compileAction : Action → Answer
  | .reject c => .reject c
  | .commit t ws => .commit t.compile (ws.map Template.compile)

@[simp] theorem action_correct (a : Action) (ρ : Assignment) :
    evaluateAnswer ρ (compileAction a) = denoteAction ρ a := by
  cases a <;> simp [evaluateAnswer, compileAction, denoteAction, List.map_map, Function.comp_def]

structure Branch where
  line : Nat
  test : Guard
  action : Action
  deriving Inhabited, Repr, DecidableEq

inductive Decision where
  | gate (line : Nat) (test : Guard) (refusal : String) (rest : Decision)
  | choose (clauses : List Branch) (fallback : Option (Nat × Action))
  deriving Inhabited, Repr, DecidableEq

def Decision.direct (line : Nat) (a : Action) : Decision :=
  .choose [⟨line,.truth true,a⟩] none

def Branch.denote (ρ : Assignment) (b : Branch) : Arm Answer :=
  ⟨b.test.denote ρ, denoteAction ρ b.action⟩

def Decision.denote (ρ : Assignment) : Decision → Handler Answer
  | .gate _ g r rest => .gate (g.denote ρ) (.reject r) (rest.denote ρ)
  | .choose bs d => .choose (bs.map (Branch.denote ρ)) (d.map fun x => denoteAction ρ x.2)

open Expr in
def Decision.compile (pre : Expr) : Decision → List Rule
  | .gate line g r rest =>
    ⟨line,conj pre (not' g.compile),.reject r⟩ :: rest.compile (conj pre g.compile)
  | .choose bs d =>
    let missing := not' (someOf (bs.map (·.test.compile)))
    bs.map (fun b => ⟨b.line, conj pre b.test.compile, compileAction b.action⟩) ++
      d.toList.map (fun (line,a) => ⟨line, conj pre missing, compileAction a⟩)

theorem Decision.expansion (d : Decision) (pre : Expr) (ρ : Assignment) :
    (d.compile pre).map (Rule.denote ρ) = (d.denote ρ).expand (pre.Holds ρ) := by
  induction d generalizing pre with
  | gate l g r rest ih =>
    simp [compile, denote, Handler.expand, ih]
    simp [Rule.denote, evaluateAnswer]
  | choose bs fallback =>
    cases fallback <;>
      simp [compile, denote, Handler.expand, List.map_map, Function.comp_def,
        Rule.denote, Branch.denote, Missing]

def Decision.Answers (d : Decision) (ρ : Assignment) (a : Answer) :=
  (d.denote ρ).Answers a

theorem compilation_preserves_semantics (d : Decision) (ρ : Assignment) (a : Answer) :
    Selected ((d.compile .yes).map (Rule.denote ρ)) a ↔ d.Answers ρ a := by
  rw [Decision.expansion, Handler.correct]
  simp [Decision.Answers]

-- Refine already bound, nominally checked expressions into the two sorts.
def Term.read : Expr → Check Term
  | .num i => return .literal i
  | .var k => return .field k
  | .choose p x y => return .select p (← read x) (← read y)
  | .op "+" x y => return .add (← read x) (← read y)
  | .op "-" x y => return .sub (← read x) (← read y)
  | .op "*" x (.num (.ofNat n)) => return .scale (← read x) n
  | .op "round_down" x (.num (.ofNat (n+1))) => return .round .down (← read x) (n+1)
  | .op "round_up" x (.num (.ofNat (n+1))) => return .round .up (← read x) (n+1)
  | .op "round_half_up" x (.num (.ofNat (n+1))) => return .round .halfUp (← read x) (n+1)
  | _ => throw "expected a linear expression"

def Guard.read : Expr → Check Guard
  | .truth b => return .truth b
  | .op "not" x _ => return .neg (← read x)
  | .op "and" x y => return .both (← read x) (← read y)
  | .op "or" x y => return .either (← read x) (← read y)
  | .op op x y => do
    let cmp ← match op with
      | "==" => pure Comparison.eq | "!=" => pure .ne
      | "<" => pure .lt | "<=" => pure .le
      | ">" => pure .gt | ">=" => pure .ge
      | _ => throw s!"expected a comparison, found {op}"
    return .compare cmp (← Term.read x) (← Term.read y)
  | _ => throw "expected a guard"

def Template.read (r : Record) : Check Template := do
  return ⟨r.tag,← r.fields.mapM (fun (k,v) => do return (k,← Term.read v))⟩

end Core
end Fox
