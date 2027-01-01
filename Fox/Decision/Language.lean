import Fox.Syntax.Parser
import Fox.Decision.Rounding
import Fox.Semantics

namespace Fox

abbrev Check := Except String
abbrev Table (α : Type) := List (String × α)
abbrev Fields := Table String
abbrev Schema := Table Fields

def ensure (n : Node) (ok : Bool) (why : String) : Check Unit :=
  unless ok do throw s!"line {n.line}: {why}"

def insert {α} (n : Node) (xs : Table α) (k : String) (v : α) : Check (Table α) := do
  ensure n (xs.lookup k |>.isNone) s!"duplicate {k}"
  return xs ++ [(k, v)]

def lookup {α} (n : Node) (xs : Table α) (k : String) : Check α := do
  let some x := xs.lookup k | throw s!"line {n.line}: unknown {k}"
  return x

inductive Domain where
  | key
  | number (lo hi : Nat)
  | instant
  deriving BEq, Inhabited, Repr, DecidableEq

namespace Core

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

def Comparison.read (s : String) : Check Comparison := do
  let ops : List Comparison := [.eq, .ne, .lt, .le, .gt, .ge]
  let some op := ops.find? (·.symbol == s) | throw s!"expected a comparison, found {s}"
  return op

-- Execute the same proposition used in Guard.denote.
instance (a b op) : Decidable (Comparison.denote a b op) := by
  cases op <;> unfold Comparison.denote <;> infer_instance

end Core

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

-- Boolean terms occur only as predicates. The evaluator represents their truth by 1.
inductive Expr where
  | num (i : Int)
  | var (name : String)
  | truth (b : Bool)
  | choose (test left right : Expr)
  | op (operator : Operator) (a b : Expr)
  deriving Inhabited, BEq, DecidableEq, Repr, Hashable

namespace Expr
def yes := truth true
def no := truth false
def not' (x : Expr) := op .neg x yes
def conj (x y : Expr) := if x = yes then y else if y = yes then x else op .both x y
def disj (x y : Expr) := if x = no then y else if y = no then x else op .either x y
def every (xs : List Expr) := xs.foldr conj yes
def someOf (xs : List Expr) := xs.foldr disj no
def names : Expr → List String
  | .var x => [x]
  | .choose p x y => (p.names ++ x.names ++ y.names).eraseDups
  | .op _ x y => (x.names ++ y.names).eraseDups
  | _ => []
def rounded : Expr → List Expr
  | .choose p x y => p.rounded ++ x.rounded ++ y.rounded
  | .op o x y => (if o matches .round _ then [.op o x y] else []) ++ x.rounded ++ y.rounded
  | _ => []
def subst (env : Table Expr) : Expr → Expr
  | .var x => (env.lookup x).getD (.var x)
  | .choose p x y => .choose (subst env p) (subst env x) (subst env y)
  | .op o x y => .op o (subst env x) (subst env y)
  | x => x

-- Match the operator here so simplifying a symbolic expression can stop
-- at the first unknown operator.
def val (env : Table Int) : Expr → Int
  | .var x => (env.lookup x).getD 0
  | .num x => x
  | .truth b => if b then 1 else 0
  | .choose p x y => if val env p == 1 then val env x else val env y
  | .op .add x y => val env x + val env y
  | .op .sub x y => val env x - val env y
  | .op .mul x y => val env x * val env y
  | .op (.round m) x y => m.denote (val env x) (val env y)
  | .op (.cmp c) x y => if c.denote (val env x) (val env y) then 1 else 0
  | .op .both x y => if val env x == 1 && val env y == 1 then 1 else 0
  | .op .either x y => if val env x == 1 || val env y == 1 then 1 else 0
  | .op .neg x _ => if val env x == 1 then 0 else 1

def holds (x : Expr) (env : Table Int) := x.val env == 1

def smt : Expr → String
  | .var x => x
  | .num i => if i < 0 then s!"(- {i.natAbs})" else toString i
  | .truth b => toString b
  | .choose p x y => s!"(ite {p.smt} {x.smt} {y.smt})"
  | .op .neg x _ => s!"(not {x.smt})"
  | .op o x y =>
    let op := match o with | .cmp .eq => "=" | .cmp .ne => "distinct" | _ => toString o
    s!"({op} {x.smt} {y.smt})"
def lean : Expr → String
  | .var x => x
  | .num i => s!"({i} : Int)"
  | .truth b => if b then "True" else "False"
  | .choose p x y => s!"(if {p.lean} then {x.lean} else {y.lean})"
  | .op .neg x _ => s!"(¬ {x.lean})"
  | .op o x y =>
    let op := match o with
      | .cmp .eq => "=" | .cmp .ne => "≠" | .cmp .le => "≤" | .cmp .ge => "≥"
      | .both => "∧" | .either => "∨" | other => toString other
    if o matches .round _ then s!"({o} {x.lean} {y.lean})" else s!"({x.lean} {op} {y.lean})"
end Expr

open Expr
abbrev Values := Table Expr
abbrev Env := Table (Expr × String)

structure Record where
  tag : String
  fields : Values := []
  deriving BEq, DecidableEq, Inhabited, Repr
abbrev Answer := Result Record Record
deriving instance Inhabited, BEq, Repr, DecidableEq for Result

def Answer.values : Answer → List Expr
  | .reject _ => []
  | .commit s ws => (s :: ws).flatMap (·.fields.map (·.2))

structure SchemaSet where
  types : Table Domain := []
  states : Schema := [("fresh", [])]
  events : Schema := []
  sinks : Schema := []
  fixed : Fields := []
  deriving Inhabited, Repr, DecidableEq

def variables (p : String) (fs : Fields) : Values :=
  fs.map fun (f, _) => (f, .var (p ++ "_" ++ f))

def scope (p : String) (fs : Fields) : Env :=
  fs.map fun (f, t) => (p ++ "." ++ f, (.var (p ++ "_" ++ f), t))

def replaceFields (p : String) (vs : Values) (x : Expr) :=
  x.subst (vs.map fun (f, v) => (p ++ "_" ++ f, v))

def Domain.bounds (t : Domain) (x : Expr) : Expr :=
  let interval := fun (l h : Nat) => conj (.op (.cmp .le) (.num l) x) (.op (.cmp .le) x (.num h))
  match t with
  | .key => yes
  | .number l h => interval l h
  | .instant => interval 0 (2^63-1)

def SchemaSet.bounds (m : SchemaSet) (fs : Fields) (vs : Values) : Expr :=
  every (fs.map fun (f,t) =>
    match m.types.lookup t, vs.lookup f with
    | some ty, some x => ty.bounds x
    | _, _ => no)

-- Keep numeral conversion reducible in the kernel.
def numeral (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun n c => n*10 + (c.toNat-48)) 0)

def duration (n : Node) : Nat :=
  let cs := n.text.toList
  let digits := cs.takeWhile Char.isDigit
  let unit := String.ofList (cs.drop digits.length)
  (numeral (String.ofList digits)).get! * (match unit with
    | "ms" => 1 | "s" => 1000 | "min" => 60000 | "h" => 3600000 | _ => 86400000)

private def fields (types : Table Domain) (n : Node) : Check Fields := do
  let mut fs := []
  for f in n.all "field" do
    let _ ← lookup f types (f.word 2)
    fs ← insert f fs (f.word 0) (f.word 2)
  return fs

def schemas (unit : Node) : Check SchemaSet := do
  ensure unit (unit.kind == "unit") "local checks require a process module"
  ensure unit (!unit.has "include" && !unit.has "policy") "resolve imports before checking, policies outside local profile"
  let mut m : SchemaSet := {}
  for n in unit.all "declaration" do
    let d := n.one "domain"
    let mut domain := Domain.key
    match n.word 0 with
    | "key" => pure ()
    | "instant" => domain := .instant
    | "type" =>
      ensure n (d.word 0 == "Int") "only Int, key and instant fields in local profile"
      let lo := (numeral (d.word 2)).get!
      let hi := (numeral (d.word 4)).get!
      ensure n (lo ≤ hi && hi < 2^31) "invalid integer range"
      domain := .number lo hi
    | _ => continue
    ensure n (n.word 1 != "Bool") "cannot redeclare built-in type Bool"
    m := {m with types := ← insert n m.types (n.word 1) domain}
  let mut ports := []
  for n in unit.all "declaration" do
    if n.has "variant" then
      ports ← insert n ports (n.word 1) ()
      for v in n.all "variant" do
        let tag := n.word 1 ++ "." ++ v.word 0
        let fs ← fields m.types (v.one "fields")
        if n.word 0 == "source" then m := {m with events := ← insert n m.events tag fs}
        else m := {m with sinks := ← insert n m.sinks tag fs}
  let p := unit.one "process"
  ensure p (m.types.lookup (p.word 3) == some .key) "invalid routing key"
  m := {m with fixed := ← fields m.types p}
  for v in p.all "variant" do
    let fs ← fields m.types (v.one "fields")
    ensure v (fs.all fun x => (m.fixed.lookup x.1).isNone) "fixed field redeclared"
    m := {m with states := ← insert v m.states (v.word 0) (m.fixed ++ fs)}
  return m

def compatible (m : SchemaSet) (actual expected : String) :=
  actual == expected || (actual == "" && (m.types.lookup expected matches some (.number ..))) ||
    (actual == "ms" && m.types.lookup expected == some .instant)

private def unwrap : Nat → Node → Node
  | 0, n => n
  | fuel+1, n =>
    if n.parts.size == 1 && !(n.arg 0).parts.isEmpty then unwrap fuel (n.arg 0)
    else if n.kind == "atom" && n.parts.size == 3 && n.word 0 == "(" then unwrap fuel (n.arg 1)
    else n

def divisionRule := "a division needs a rounding, and it goes last: " ++
  "round_down(x / 100), round_up(x / 100) or round_half_up(x / 100)"

-- Split a rounding atom into the value being divided and the divisor.
def division (n : Node) : Check (Node × Nat) := do
  let x := unwrap n.depth (n.arg 2)
  let size := x.parts.size
  ensure n (size > 2 && x.word (size-2) == "/") divisionRule
  let some d := numeral (x.word (size-1)) | throw s!"line {n.line}: {divisionRule}"
  ensure n (d > 0) "division by zero"
  return (.mk x.kind x.line (x.parts.extract 0 (size-2)), d)

namespace Expression

-- Only a literal can acquire the name of the other operand.
def commonType (m : SchemaSet) (n : Node) (a b message : String) : Check String := do
  if compatible m a b then return b
  if compatible m b a then return a
  throw s!"line {n.line}: {message}"

def atom (m : SchemaSet) (env : Env) (read : Node → Check (Expr × String))
    (n : Node) : Check (Expr × String) := do
  let s := n.text
  if n.word 0 == "(" && n.parts.size == 3 then return ← read (n.arg 1)
  if let some mode := Core.Rounding.all.find? (·.symbol == n.word 0) then
    let (numerator,d) ← division n
    let (x,t) ← read numerator
    ensure n (compatible m "" t) "expected numeric expression"
    return (.op (.round mode) x (.num d),t)
  if n.word 0 == "(" && n.parts.size == 8 && n.word 1 == "if" then
    let (p,pt) ← read (n.arg 2)
    let (x,a) ← read (n.arg 4)
    let (y,b) ← read (n.arg 6)
    let message := "conditional needs a predicate and two values of the same type"
    ensure n (pt == "Bool" && a != "Bool") message
    return (.choose p x y,← commonType m n a b message)
  if let some i := numeral s then return (.num i, "")
  if s.endsWith "ms" then
    if let some i := numeral (String.ofList (s.toList.dropLast.dropLast)) then return (.num i, "ms")
  if s == "true" || s == "false" then return (.truth (s == "true"), "Bool")
  ensure n (n.parts.size == 1 || (n.parts.size == 3 && n.word 1 == "."))
    "expression outside local profile"
  return ← lookup n env s

def step (m : SchemaSet) (read : Node → Check (Expr × String)) (n : Node)
    (i : Nat) (left : Expr × String) : Check (Expr × String) := do
  let (x,a) := left
  let op := n.word i
  ensure n (op != "/") divisionRule
  if op == "*" then
    ensure n (compatible m "" a) "expected numeric expression"
    let some k := numeral (n.word (i+1)) | throw s!"line {n.line}: expected a natural factor"
    return (.op .mul x (.num k),a)
  let (y,b) ← read (n.arg (i+1))
  if ["and","or","implies"].contains op then
    ensure n (a == "Bool" && b == "Bool") "expected Boolean operands"
    let test := if op == "implies" then disj (not' x) y
      else .op (if op == "and" then .both else .either) x y
    return (test,"Bool")
  let t ← commonType m n a b s!"type mismatch {a} and {b}"
  ensure n (t != "Bool") "Boolean equality outside local profile"
  if op == "+" || op == "-" then
    ensure n (compatible m "" t) "expected numeric operands"
    return (.op (if op == "+" then .add else .sub) x y,t)
  ensure n (t != "ms") "ambiguous literal types"
  let rel ← Core.Comparison.read op
  ensure n (m.types.lookup t != some .key || !rel.requiresOrder) "ordered key"
  return (.op (.cmp rel) x y,"Bool")

def read : Nat → SchemaSet → Env → Table String → Node → Check (Expr × String)
  | 0, _, _, _, _ => throw "invalid expression tree"
  | fuel+1, m, env, tags, n => do
    let child := read fuel m env tags
    if n.kind == "atom" then return ← atom m env child n
    if n.word 0 == "not" then
      let (a,t) ← child (n.arg 1)
      ensure n (t == "Bool") "not requires Bool"
      return (not' a,t)
    if n.parts.size == 3 && n.word 1 == "is" then
      let side := n.word 0
      let name := (n.arg 2).text
      discard <| lookup n (if side == "event" then m.events else m.states) name
      let actual ← lookup n tags side
      return (.truth (name == actual), "Bool")
    let mut result ← child (n.arg 0)
    for i in [1:n.parts.size:2] do result ← step m child n i result
    return result

end Expression

def expression (m : SchemaSet) (env : Env) (n : Node) (tags : Table String := []) :=
  Expression.read n.depth m env tags n

def predicate (m : SchemaSet) (env : Env) (n : Node) (tags : Table String := []) : Check Expr := do
  let (x,t) ← expression m env n tags
  ensure n (t == "Bool") "expected predicate"
  return x

-- Project into schema order only after checking the name attached to each
-- expression. In particular a named constant is not a fresh numeric literal.
def Fields.bind (fs : Fields) (m : SchemaSet) (n : Node) (tag : String) (args : Env) :
    Check Values :=
  fs.mapM fun (f,t) => do
    let (x,ty) ← lookup n args f
    ensure n (ty != "Bool" && compatible m ty t) s!"wrong type for {tag}.{f}, expected {t}, found {ty}"
    return (f,x)

def construct (m : SchemaSet) (schema : Schema) (env : Env) (fixed : Env) (n : Node)
    (tags : Table String := []) : Check Record := do
  let tag := (n.arg 0).text
  let fs ← lookup n schema tag
  let mut args := fixed
  for a in (n.one "arguments").all "argument" do
    let v ← if a.parts.size == 1 then lookup a env (a.word 0) else expression m env (a.arg 2) tags
    args ← insert a args (a.word 0) v
  ensure n (args.length == fs.length) s!"wrong fields for {tag}"
  return ⟨tag,← Fields.bind fs m n tag args⟩

end Fox
