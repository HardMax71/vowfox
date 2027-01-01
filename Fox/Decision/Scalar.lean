import Fox.Decision.Decimal
import Fox.Decision.Scope

/- Lower finite choices and fixed-point values only after checking their
   nominal types. Policies are closed expression templates. An argument
   cannot capture a process binding inside the policy that consumes it. -/
namespace Fox.Scalar

def token (l : Nat) (x : String) : Node := .mk x l #[]
def atom (l : Nat) (x : String) : Node := .mk "atom" l #[token l x]
def num (l i : Nat) := atom l (toString i)
def binary (x : Node) (op : String) (y : Node) := Node.mk "expr" x.line #[x,token x.line op,y]
def choose (g a b : Node) :=
  let t := token g.line
  Node.mk "atom" g.line #[t "(",t "if",g,t "then",a,t "else",b,t ")"]
def rounded (mode : String) (x : Node) (d : Nat) :=
  let t := token x.line
  Node.mk "atom" x.line #[t mode,t "(",binary x "/" (t (toString d)),t ")"]
def integer (l lo hi : Nat) :=
  let t := token l
  Node.mk "domain" l #[t "Int",t "[",t (toString lo),t "..",t (toString hi),t "]"]

def decimal? (s : String) : Option (Nat × Nat) :=
  (Decimal.literal s).map fun d => (d.mantissa.toNat,d.exponent)

def fields (n : Node) : Fields :=
  ((n.one "fields").all "field").map fun f => (f.word 0,f.word 2)

structure Policy where
  args : Fields
  result : String
  body : Node
  deriving Inhabited

structure Context where
  kinds : Table String := []
  scales : Table Nat := []
  choices : Table (List String) := []
  labels : Table (String × Nat) := []
  policies : Table Policy := []
  states : Schema := []
  events : Schema := []
  sinks : Schema := []
  fixed : Fields := []

def advanced (d : Node) := d.has "domain" &&
  ((d.one "domain").has "decimal" || (d.one "domain").has "|")

def literalTypes (unit : Node) : Table Node :=
  ((unit.all "declaration").filter advanced).map fun d => (d.word 1,d.one "domain")

private def declare (ctx : Context) (n : Node) : Check (Context × Node) := do
  let name := n.word 1
  if n.has "variant" then
    let source := n.word 0 == "source"
    let mut ports := if source then ctx.events else ctx.sinks
    for v in n.all "variant" do ports ← insert v ports (name ++ "." ++ v.word 0) (fields v)
    return (if source then {ctx with events := ports} else {ctx with sinks := ports},n)
  let d := n.one "domain"
  let kind := if n.word 0 != "type" then n.word 0 else if d.has "|" then "choice" else d.word 0
  let c := {ctx with kinds := ← insert n ctx.kinds name kind}
  if kind == "decimal" then
    let some (lo,k) := decimal? (d.word 2) | throw "invalid decimal lower bound"
    let some (hi,j) := decimal? (d.word 4) | throw "invalid decimal upper bound"
    ensure d (k == j && lo ≤ hi && hi < 2^31) "invalid decimal bounds or inconsistent scale"
    return ({c with scales := (name,k)::c.scales},
      .mk n.kind n.line (n.parts.set! 3 (integer d.line lo hi)))
  if kind == "choice" then
    let mut labels := c.labels
    for tag in d.names, i in [:d.names.length] do labels ← insert d labels tag (name,i)
    return ({c with choices := (name,d.names)::c.choices,labels},
      .mk n.kind n.line (n.parts.set! 3 (integer d.line 0 (d.names.length-1))))
  return (c,n)

-- Literals acquire their type from the receiving field or the other operand.
private def fits (c : Context) (actual expected : String) :=
  actual == expected || (actual == "#int" && c.kinds.lookup expected == some "Int") ||
    (actual == "#ms" && c.kinds.lookup expected == some "instant") ||
    (c.scales.lookup expected).any (fun n => actual == "#decimal" ++ toString n)

private def arithmetic (c : Context) (ty : String) :=
  ty == "#int" || "#decimal".toList.isPrefixOf ty.toList ||
  c.kinds.lookup ty == some "Int" || (c.scales.lookup ty).isSome

private def describe (c : Context) (ty : String) : String := Id.run do
  if let some k := c.scales.lookup ty then return s!"{ty} ({k} fractional digits)"
  if ty == "#int" then return "an integer"
  if ty == "#ms" then return "an instant"
  if ty == "#key" then return "a quoted key"
  if "#decimal".toList.isPrefixOf ty.toList then
    let scale := String.ofList (ty.toList.drop "#decimal".length)
    return if scale == "1" then "a decimal with 1 fractional digit" else
      s!"a decimal with {scale} fractional digits"
  return ty

private def requireType (c : Context) (n : Node) (ty expected : String) : Check Unit :=
  ensure n (fits c ty expected) s!"expected {describe c expected}, found {describe c ty}"

private def substitute (params : Table Node) (body : Node) :=
  Node.fold (fun k l children =>
    let n := Node.mk k l children.toArray
    if k == "atom" && children.length == 1 then (params.lookup (n.word 0)).getD n else n) body

private def negate (x : Node) := Node.mk "negation" x.line #[token x.line "not",x]

private def conditional (result : String) (p x y : Node) :=
  if result == "Bool" then binary (binary p "and" x) "or" (binary (negate p) "and" y)
  else choose p x y

private abbrev Value := Node × String

private def read : Nat → Context → Fields → Node → Check Value
  | 0,_,_,_ => .error "invalid expression tree"
  | fuel+1,c,env,n => do
    let eval := read fuel c env
    if n.kind == "atom" then
      if n.word 0 == "(" && n.parts.size == 3 then return ← eval (n.arg 1)
      if n.word 0 == "(" && n.parts.size == 8 then
        let (p,pt) ← eval (n.arg 2)
        let (x,a) ← eval (n.arg 4)
        let (y,b) ← eval (n.arg 6)
        ensure n (pt == "Bool" && (fits c a b || fits c b a)) "incompatible conditional"
        return (conditional a p x y,if a.toList.head? == some '#' then b else a)
      if roundings.contains (n.word 0) then
        let (numerator,d) ← division n
        let (x,t) ← eval numerator
        ensure n (arithmetic c t) "expected numeric expression"
        return (rounded (n.word 0) x d,t)
      if n.parts.size > 1 && n.word 1 == "(" then
        let f ← lookup n c.policies (n.word 0)
        let args := n.all "expr"
        ensure n (args.length == f.args.length) s!"wrong argument count for {n.word 0}"
        let mut values := []
        for arg in args, (name,ty) in f.args do
          let (v,t) ← eval arg
          requireType c arg t ty
          values := (name,v)::values
        return (substitute values f.body,f.result)
      let s := n.text
      if let some (ty,i) := c.labels.lookup s then return (num n.line i,ty)
      if let some (v,k) := decimal? s then return (num n.line v,"#decimal" ++ toString k)
      if (numeral s).isSome then return (n,"#int")
      if s.endsWith "ms" && (numeral (String.ofList s.toList.dropLast.dropLast)).isSome then return (n,"#ms")
      if s == "true" || s == "false" then return (n,"Bool")
      if s.toList.head? == some '"' then return (n,"#key")
      return (n,← lookup n env s)
    if n.word 0 == "not" then
      let (x,t) ← eval (n.arg 1)
      requireType c n t "Bool"
      return (.mk "negation" n.line #[n.arg 0,x],"Bool")
    if n.parts.size == 3 && n.word 1 == "is" then return (n,"Bool")
    let (a,t) ← eval (n.arg 0)
    let mut x := a
    let mut ty := t
    for i in [1:n.parts.size:2] do
      let op := n.word i
      ensure n (op != "/") divisionRule
      if op == "*" then
        ensure n (arithmetic c ty) "expected numeric expression"
        x := binary x op (n.arg (i+1))
        continue
      let (y,u) ← eval (n.arg (i+1))
      ensure n (fits c u ty || fits c ty u) s!"type mismatch between {describe c ty} and {describe c u}"
      if ty.toList.head? == some '#' then ty := u
      if ["and","or","implies"].contains op then
        requireType c n ty "Bool"
      else if op == "+" || op == "-" then
        ensure n (arithmetic c ty) s!"arithmetic on {ty}"
      else
        let rel ← Core.Comparison.read op
        if ty == "Bool" && !rel.requiresOrder then
          x := if rel == .eq then conditional ty x y (negate y) else conditional ty x (negate y) y
          continue
        ensure n (!rel.requiresOrder || arithmetic c ty || c.kinds.lookup ty == some "instant")
          s!"ordered comparison on {ty}"
        ty := "Bool"
      x := binary x op y
    return (x,ty)

private def value (c : Context) (env : Fields) (n : Node) := read n.depth c env n

private def matchGuards (c : Context) (env : Fields) (arg : Node) (groups : List Node) :
    Check (List Node) := do
  let (x,t) ← value c env arg
  let names ← lookup arg c.choices t
  let mut seen := []
  let mut guards := []
  for group in groups do
    let mut tests := []
    for label in group.names do
      let (owner,i) ← lookup group c.labels label
      ensure group (owner == t && !seen.contains label) s!"invalid or repeated {t} choice {label}"
      seen := label :: seen
      tests := binary x Core.Comparison.eq.symbol (num group.line i) :: tests
    guards := guards ++ [tests.tail!.foldl (binary · "or" ·) tests.head!]
  ensure arg (seen.length == names.length) s!"incomplete match, missing {names.filter (!seen.contains ·)}"
  return guards

private def policy (c : Context) (n : Node) : Check Context := do
  let name := n.word 1
  let args := fields n
  let result := n.word 6
  ensure n ((args.map Prod.fst).eraseDups.length == args.length) "duplicate policy argument"
  for ty in result :: args.map Prod.snd do
    if ty != "Bool" then discard <| lookup n c.kinds ty
  let b := n.one "policyBody"
  let captures := Node.fold (α := Bool) (fun k _ xs => k == "is" || xs.any id) b
  ensure b (!captures) "policy cannot inspect state or event tags"
  let xs := b.all "expr"
  let (guards,results) ← if b.has "match" then do
      let gs ← matchGuards c args xs.head! (b.all "tags")
      pure (gs.dropLast,xs.tail!)
    else do
      ensure b (b.has "else") "a policy needs an else result or an exhaustive match"
      let mut gs := []
      let mut rs := []
      for j in [:xs.length-1:2] do
        let (g,t) ← value c args xs[j]!
        requireType c b t "Bool"
        gs := gs ++ [g]
        rs := rs ++ [xs[j+1]!]
      pure (gs,rs ++ [xs.getLast!])
  let values ← results.mapM fun r => do
    let (x,t) ← value c args r
    requireType c r t result
    return x
  let body := (guards.zip values).foldr (fun p rest => conditional result p.1 p.2 rest) values.getLast!
  return {c with policies := ← insert n c.policies name ⟨args,result,body⟩}

private def qualify (side : String) (fs : Fields) : Fields :=
  fs.map fun (name,t) => (side ++ "." ++ name,t)

private def extendScope (c : Context) (n : Node) (env : Fields) : Check Fields := do
  if n.kind == "block" then
    let (aliases,fs) ← Schema.blockScope c.states n
    return aliases ++ c.fixed ++ qualify "state" fs
  if n.kind == "start" || (n.kind == "route" && n.has "input") then
    let input := n.one "input"
    let fs ← lookup input c.events (input.one "port").text
    return (← bindingTypes input fs) ++ qualify "event" fs ++ env
  if n.kind == "example" then
    let mut given := []
    for i in [:n.parts.size] do
      if n.word i == "names" then
        given := given ++ (n.arg i).names.map fun f => (f,n.word (i+2))
    return given
  if n.kind == "invariant" then
    return qualify "state" (← Schema.sharedState c.states n (n.one "tags").names)
  if (n.kind == "contract" || n.kind == "cover") && n.has "premise" then
    let q := n.one "premise"
    -- Both "fresh" and "any" include a case without saved fields.
    let states ← Schema.sharedState c.states n (q.one "tags").names
    let events ← if let some port := q.find? "port" then lookup port c.events port.text
      else if q.has "duration" then pure [] else Fields.shared n "event" (c.events.map Prod.snd)
    return qualify "state" states ++ qualify "event" events
  if n.kind == "outcome" && n.has "ensuring" then
    return qualify "next" (← lookup n c.states (n.word 2)) ++ env
  return env

private def wrap (n : Node) := Node.mk "expr" n.line #[n]

private def visit : Nat → Context → Fields → Node → Check Node
  | 0,_,_,_ => .error "invalid process tree"
  | fuel+1,c,env,n => do
    if n.parts.isEmpty then return n
    let env ← extendScope c n env
    let map := visit fuel c env
    if n.kind == "record" || n.kind == "request" then
      -- The grammar also uses "request" for the input of an example step.
      let fs ← lookup n (if n.kind == "record" then c.states else c.events ++ c.sinks) (n.arg 0).text
      if !n.has "arguments" then return n
      let args := n.one "arguments"
      let mut parts := #[]
      for a in args.parts do
        if a.kind != "argument" || a.parts.size == 1 then
          parts := parts.push a
          continue
        let expected ← lookup a fs (a.word 0)
        let (x,t) ← value c env (a.arg 2)
        unless t == "#key" && c.kinds.lookup expected == some "key" do requireType c a t expected
        parts := parts.push (Node.mk "argument" a.line (a.parts.set! 2 (wrap x)))
      return .mk n.kind n.line (n.parts.set! 1 (.mk "arguments" args.line parts))
    if n.kind == "expr" then
      let (x,t) ← value c env n
      requireType c n t "Bool"
      return wrap x
    if n.kind == "body" && n.has "match" then
      let before := n.parts.toList.takeWhile (·.kind != "match")
      let test := (n.all "expr").getLast!
      let gs ← matchGuards c env test (n.all "tags")
      let mut parts := (← before.mapM map).toArray
      for g in gs, r in n.all "result" do
        parts := parts ++ #[token r.line "when",wrap g,token r.line "->",← map r]
      return .mk "body" n.line parts
    return .mk n.kind n.line (← n.parts.mapM map)

def expand (unit : Node) : Check Node := do
  let decls := unit.all "declaration"
  if !unit.has "policy" && !decls.any advanced then return unit
  let p := unit.one "process"
  let fixed := (p.all "field").map fun f => (f.word 0,f.word 2)
  let states := (p.all "variant").map fun v => (v.word 0,fixed ++ fields v)
  let mut c : Context := {fixed,states}
  let mut parts := unit.parts.extract 0 2 ++ (unit.find? "versionLabel").toArray
  for d in decls do
    let (next,lowered) ← declare c d
    c := next
    parts := parts.push lowered
  for d in unit.all "policy" do c ← policy c d
  for node in p :: unit.all "annotation" do
    parts := parts.push (← visit node.depth c [] node)
  return .mk "unit" unit.line parts

end Fox.Scalar
