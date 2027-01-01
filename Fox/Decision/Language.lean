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

-- Boolean terms occur only as predicates. The evaluator represents their truth by 1.
inductive Expr where
  | num (i : Int)
  | var (name : String)
  | truth (b : Bool)
  | choose (test left right : Expr)
  | op (symbol : String) (a b : Expr)
  deriving Inhabited, BEq, DecidableEq, Repr, Hashable

namespace Expr
def yes := truth true
def no := truth false
def not' (x : Expr) := op "not" x yes
def conj (x y : Expr) := if x = yes then y else if y = yes then x else op "and" x y
def disj (x y : Expr) := if x = no then y else if y = no then x else op "or" x y
def every (xs : List Expr) := xs.foldr conj yes
def someOf (xs : List Expr) := xs.foldr disj no
def names : Expr → List String
  | .var x => [x]
  | .choose p x y => (p.names ++ x.names ++ y.names).eraseDups
  | .op _ x y => (x.names ++ y.names).eraseDups
  | _ => []
def rounded : Expr → List Expr
  | .choose p x y => p.rounded ++ x.rounded ++ y.rounded
  | .op o x y => (if roundings.contains o then [.op o x y] else []) ++ x.rounded ++ y.rounded
  | _ => []
def subst (env : Table Expr) : Expr → Expr
  | .var x => (env.lookup x).getD (.var x)
  | .choose p x y => .choose (subst env p) (subst env x) (subst env y)
  | .op o x y => .op o (subst env x) (subst env y)
  | x => x

-- Matching arithmetic operators here lets Lean simplify a known operator
-- without expanding the whole dispatch when the symbol is a variable.
def val (env : Table Int) : Expr → Int
  | .var x => (env.lookup x).getD 0
  | .num x => x
  | .truth b => if b then 1 else 0
  | .choose p x y => if val env p == 1 then val env x else val env y
  | .op "+" x y => val env x + val env y
  | .op "-" x y => val env x - val env y
  | .op "*" x y => val env x * val env y
  | .op "round_down" x y => round_down (val env x) (val env y)
  | .op "round_up" x y => round_up (val env x) (val env y)
  | .op "round_half_up" x y => round_half_up (val env x) (val env y)
  | .op o x y =>
    let a := val env x
    let b := val env y
    match o with
    | "==" => if a == b then 1 else 0
    | "!=" => if a != b then 1 else 0
    | "<" => if a < b then 1 else 0
    | "<=" => if a ≤ b then 1 else 0
    | ">" => if a > b then 1 else 0
    | ">=" => if a ≥ b then 1 else 0
    | "and" => if a == 1 && b == 1 then 1 else 0
    | "or" => if a == 1 || b == 1 then 1 else 0
    | "not" => if a == 1 then 0 else 1
    | _ => panic! "unknown operator"

def holds (x : Expr) (env : Table Int) := x.val env == 1

def smt : Expr → String
  | .var x => x
  | .num i => if i < 0 then s!"(- {i.natAbs})" else toString i
  | .truth b => toString b
  | .choose p x y => s!"(ite {p.smt} {x.smt} {y.smt})"
  | .op "not" x _ => s!"(not {x.smt})"
  | .op o x y =>
    let op := if o == "==" then "=" else if o == "!=" then "distinct" else o
    s!"({op} {x.smt} {y.smt})"
def lean : Expr → String
  | .var x => x
  | .num i => s!"({i} : Int)"
  | .truth b => if b then "True" else "False"
  | .choose p x y => s!"(if {p.lean} then {x.lean} else {y.lean})"
  | .op "not" x _ => s!"(¬ {x.lean})"
  | .op o x y =>
    let op := match o with
      | "==" => "=" | "!=" => "≠" | "<=" => "≤" | ">=" => "≥"
      | "and" => "∧" | "or" => "∨" | other => other
    if roundings.contains o then s!"({o} {x.lean} {y.lean})" else s!"({x.lean} {op} {y.lean})"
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
  let interval := fun (l h : Nat) => conj (.op "<=" (.num l) x) (.op "<=" x (.num h))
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

private def numeric (m : SchemaSet) (t : String) :=
  t == "" || match m.types.lookup t with | some (.number ..) => true | _ => false

def compatible (m : SchemaSet) (actual expected : String) :=
  actual == expected || (actual == "" && numeric m expected) ||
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

private def expressionAt : Nat → SchemaSet → Env → Node → Check (Expr × String)
  | 0, _, _, _ => throw "invalid expression tree"
  | fuel+1, m, env, n => do
  let expression := expressionAt fuel
  if n.kind == "atom" then
    let s := n.text
    if n.word 0 == "(" && n.parts.size == 3 then return ← expression m env (n.arg 1)
    if roundings.contains (n.word 0) then
      let (numerator,d) ← division n
      let (x,t) ← expression m env numerator
      ensure n (numeric m t) "expected numeric expression"
      return (.op (n.word 0) x (.num d),t)
    if n.word 0 == "(" && n.parts.size == 8 && n.word 1 == "if" then
      let (p,pt) ← expression m env (n.arg 2)
      let (x,a) ← expression m env (n.arg 4)
      let (y,b) ← expression m env (n.arg 6)
      ensure n (pt == "Bool" && a != "Bool" && (compatible m a b || compatible m b a))
        "conditional needs a predicate and two values of the same type"
      return (.choose p x y, if a == "" || a == "ms" then b else a)
    if let some i := numeral s then return (.num i, "")
    if s.endsWith "ms" then
      if let some i := numeral (String.ofList (s.toList.dropLast.dropLast)) then return (.num i, "ms")
    if s == "true" || s == "false" then return (.truth (s == "true"), "Bool")
    ensure n (n.parts.size == 1 || (n.parts.size == 3 && n.word 1 == "."))
      "expression outside local profile"
    return ← lookup n env s
  if n.word 0 == "not" then
    let (a,t) ← expression m env (n.arg 1)
    ensure n (t == "Bool") "not requires Bool"
    return (not' a,t)
  if n.parts.size == 3 && n.word 1 == "is" then
    let side := n.word 0
    let name := (n.arg 2).text
    discard <| lookup n (if side == "event" then m.events else m.states) name
    let (_,actual) ← lookup n env ("@" ++ side)
    return (.truth (name == actual), "Bool")
  let (a,t) ← expression m env (n.arg 0)
  let mut x := a
  let mut ty := t
  for i in [1:n.parts.size:2] do
    let op := n.word i
    ensure n (op != "/") divisionRule
    if op == "*" then
      ensure n (numeric m ty) "expected numeric expression"
      x := .op "*" x (.num (numeral (n.word (i+1))).get!)
      continue
    let (y,u) ← expression m env (n.arg (i+1))
    if ["and","or","implies"].contains op then
      ensure n (ty == "Bool" && u == "Bool") "expected Boolean operands"
      x := if op == "implies" then disj (not' x) y else .op op x y
    else
      ensure n (compatible m ty u || compatible m u ty) s!"type mismatch {ty} and {u}"
      if ty == "" || ty == "ms" then ty := u
      ensure n (ty != "Bool") "Boolean equality outside local profile"
      if op == "+" || op == "-" then
        ensure n (numeric m ty) "expected numeric operands"
      else
        ensure n (ty != "ms") "ambiguous literal types"
        ensure n (m.types.lookup ty != some .key || ["==","!="].contains op) "ordered key"
        ty := "Bool"
      x := .op op x y
  return (x, ty)

def expression (m : SchemaSet) (env : Env) (n : Node) :=
  expressionAt n.depth m env n

def predicate (m : SchemaSet) (env : Env) (n : Node) : Check Expr := do
  let (x,t) ← expression m env n
  ensure n (t == "Bool") "expected predicate"
  return x

def construct (m : SchemaSet) (schema : Schema) (env : Env) (fixed : Env) (n : Node) :
    Check Record := do
  let tag := (n.arg 0).text
  let fs ← lookup n schema tag
  let mut args := fixed
  for a in (n.one "arguments").all "argument" do
    let v ← if a.parts.size == 1 then lookup a env (a.word 0) else expression m env (a.arg 2)
    args ← insert a args (a.word 0) v
  ensure n (args.length == fs.length) s!"wrong fields for {tag}"
  let values ← fs.mapM fun (f,t) => do
    let (x,ty) ← lookup n args f
    ensure n (compatible m ty t) s!"wrong type for {tag}.{f}, expected {t}, found {ty}"
    return (f,x)
  return ⟨tag,values⟩

end Fox
