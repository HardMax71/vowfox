import Fox.Decision.Denotation
import Fox.Decision.Scope

namespace Fox
open Expr

structure Claim where
  label : String
  condition : Expr
  reason : String := ""
  target : String := ""
  fields : Option Values := none
  guarantee : Expr := yes
  work : Option (List Record) := none
  forbidden : String := ""
  deriving Inhabited, Repr, DecidableEq

def Claim.exact (c : Claim) := c.reason != "" || (c.fields.isSome && c.work.isSome)

structure Route where
  state : String
  event : String
  domain : Expr
  handler : Core.Decision
  explicit : Bool
  reversible : Bool
  claims : List Claim := []
  deriving Inhabited, Repr, DecidableEq

def Route.rules (r : Route) := r.handler.compile .yes

structure Program extends SchemaSet where
  name : String
  invs : Table (Table Expr) := []
  timers : Table Nat := []
  routes : List Route := []
  complete : Bool := false
  annotations : List Node := []
  deriving Inhabited, Repr

def Program.inv (m : Program) (s : String) : Expr :=
  every (((m.invs.lookup s).getD []).map Prod.snd)

def Program.env (m : Program) (s e : String) : Env :=
  scope "state" (m.states.lookup s).get! ++ scope "event" ((m.events.lookup e).getD [])

-- Tag tests use route metadata, never a placeholder expression in Env.
def routeTags (s e : String) : Table String := [("state",s),("event",e)]

def Program.fixedEnv (m : Program) (s : String) (env : Env) (n : Node) : Check Env :=
  m.fixed.mapM fun (f,t) => do
    let x ← lookup n env ((if s == "fresh" then "event." else "state.") ++ f)
    ensure n (x.2 == t) s!"missing fixed field {f}"
    return (f,x)

def Program.bindings (m : Program) (n : Node) (p : String) (env : Env) : Check Env := do
  let mut result := env
  let mut seen := []
  for b in (n.one "bindings").all "binding" do
    let name := b.word 0
    ensure b (!seen.contains name && (p != "state." || (m.fixed.lookup name).isNone))
      s!"invalid repeated or fixed binding {name}"
    seen := name :: seen
    let some last := b.parts.back? | throw s!"line {b.line}: missing binding name"
    let localName := last.kind
    ensure b (name == localName || (m.fixed.lookup localName).isNone) s!"binding shadows fixed field {localName}"
    result ← insert b result localName (← lookup b env (p ++ name))
  return result

-- A fresh case borrows fixed fields from its opening event. Subsequent
-- handlers can read them by name without another pattern binding.
def Program.handlerEnv (m : Program) (s e : String) (pat src : Node) : Check (Env × Env) := do
  let env := m.env s e
  let fixed ← m.fixedEnv s env src
  let env ← m.bindings pat "state." (if s == "fresh" then env else fixed ++ env)
  let env ← m.bindings (src.one "input") "event." env
  return (env,fixed)

-- A matching clause introduces equality itself. Keep the tests in source
-- order and omit the initial true, as Expr.conj does for a first field.
def Core.Guard.matchField (prior : Check Core.Guard) (x y : Expr) : Check Core.Guard := do
  let g ← prior
  let test : Check Core.Guard := do return .compare .eq (← Core.Term.read x) (← Core.Term.read y)
  match g with
  | .truth true => test
  | _ => return .both g (← test)

def matchingGuard (b : Node) (env : Env) (fields : List String) : Check Core.Guard := do
  -- Finish nominal checks before reporting a malformed term.
  let mut eligible : Check Core.Guard := pure (.truth true)
  for f in fields do
    let (x,tx) ← lookup b env ("state." ++ f)
    let (y,ty) ← lookup b env ("event." ++ f)
    ensure b (tx == ty) s!"matching incompatible {f}"
    eligible := Core.Guard.matchField eligible x y
  eligible

private def bindHandler (m : Program) (s e : String) (pat src : Node) : Check Core.Decision := do
  let (env,fixed) ← m.handlerEnv s e pat src
  let tags := routeTags s e
  let commit := fun (n : Node) => do
    let next ← construct m.toSchemaSet m.states env fixed (n.one "record") tags
    let ws ← (n.all "request").mapM (construct m.toSchemaSet m.sinks env [] · tags)
    pure (Result.commit (← Core.Template.read next) (← ws.mapM Core.Template.read))
  if e == "after" then
    ensure src (((src.one "move").arg 0).word 0 != s) "timer must leave its state"
    return .direct src.line (← commit (src.one "move"))
  let b := (src.one "handler").one "body"
  ensure b (!b.has "match") "match outside local profile"
  let mut gates := []
  if let some names := b.find? "names" then
    ensure b (names.names.eraseDups == names.names) "repeated matching field"
    gates := [(names.line, ← matchingGuard b env names.names, (b.one "refusal").word 1)]
  let mut guards ← (b.all "expr").mapM fun n => predicate m.toSchemaSet env n tags >>= Core.Guard.read
  if b.has "require" then
    let r := (b.all "refusal").getLast!
    gates := (r.line, guards.head!, r.word 1) :: gates
    guards := guards.drop 1
  let answers := b.all "result"
  if guards.isEmpty then guards := [.truth true]
  let mut choices := []
  let mut fallback := none
  for a in answers, i in [:answers.length] do
    let d ← if let some r := a.find? "refusal" then pure (.reject (r.word 1))
            else commit (a.one "move")
    match guards[i]? with
    | some g => choices := Core.Branch.mk a.line g d :: choices
    | none => fallback := some (a.line,d)
  let mut handler := Core.Decision.choose choices.reverse fallback
  for (line,test,reason) in gates do handler := .gate line test reason handler
  return handler

def claim (m : Program) (c : Node) (s e : String) (env : Env) : Check Claim := do
  let tags := routeTags s e
  let q := c.one "premise"
  let o := c.one "outcome"
  let test ← if let some p := q.find? "expr" then predicate m.toSchemaSet env p tags else pure yes
  let condition := if c.has "within" then conj (m.inv s) test else test
  let base : Claim := { label := c.word 1, condition }
  if o.word 0 == "reject" then return {base with reason := o.word 1}
  if o.word 0 == "not" then
    let forbidden := (o.one "port").text
    let _ ← lookup o m.sinks forbidden
    return {base with forbidden}
  let wc := o.one "requestCheck"
  let work ← if wc.word 0 == "any" then pure none else
    some <$> (wc.all "request").mapM (construct m.toSchemaSet m.sinks env [] · tags)
  if let some recNode := o.find? "record" then
    let target ← construct m.toSchemaSet m.states env (← m.fixedEnv s env c) recNode tags
    return {base with target := target.tag, fields := some target.fields, work}
  let target := o.word 2
  let fs ← lookup o m.states target
  let guarantee ← if let some expr := o.find? "expr" then
    predicate m.toSchemaSet (scope "next" fs ++ env) expr tags else pure yes
  return {base with target, guarantee, work}

private def attach (m : Program) (c : Node) (reasons : List String) : Check Program := do
  let q := c.one "premise"
  let states := if let some tags := q.find? "tags" then tags.names else
    if q.word 1 == "fresh" then ["fresh"] else m.states.map Prod.fst
  for s in states do
    let _ ← lookup q m.states s
    if let some dur := q.find? "duration" then
      ensure q (m.timers.lookup s == some (duration dur)) s!"{c.word 1}: timer mismatch"
  let events := if let some port := q.find? "port" then [port.text] else
    if q.has "duration" then ["after"] else m.events.map Prod.fst
  let applies := fun (r : Route) => states.contains r.state && events.contains r.event
  let selected := m.routes.filter applies
  ensure q (!selected.isEmpty) "no matching route or unknown event"
  let first := selected.head!
  let common := Table.common (selected.map fun r => m.env r.state r.event)
  if c.kind == "cover" && !c.has "outcome" then
    if let some test := q.find? "expr" then discard <| predicate m.toSchemaSet common test (routeTags first.state first.event)
    return m
  let routes ← m.routes.mapM fun r => do
    if !applies r then return r
    let req ← claim m c r.state r.event common
    ensure c (req.reason == "" || reasons.contains req.reason) s!"unknown refusal {req.reason}"
    return {r with claims := r.claims ++ [req]}
  return {m with routes}

def compile (unit : Node) : Check Program := do
  let schemas ← schemas unit
  let p := unit.one "process"
  let annotations := (unit.all "annotation").map (·.arg 0)
  let mut m : Program := {toSchemaSet := schemas, name := (unit.arg 1).text, annotations}
  let mut handlers : Table (Node × Node) := []
  for src in p.all "start" do
    let e := ((src.one "input").one "port").text
    let _ ← lookup src m.events e
    handlers ← insert src handlers ("fresh/" ++ e) (default,src)
  for b in p.all "block" do
    if (b.all "pattern").length > 1 then discard <| Schema.blockScope m.states b
    for pat in b.all "pattern" do
      let s := pat.word 0
      let _ ← lookup pat m.states s
      for r in b.all "route" do
        let mut e := "after"
        if r.word 0 == "after" then
          let delay := duration (r.arg 1)
          ensure r (delay > 0) "invalid timer"
          m := {m with timers := ← insert r m.timers s delay}
        else
          e := ((r.one "input").one "port").text
          let _ ← lookup r m.events e
        handlers ← insert r handlers (s ++ "/" ++ e) (pat,r)
  for (e,_) in m.events do
    ensure p (handlers.any fun x => x.1.endsWith ("/" ++ e)) s!"no explicit handler for {e}"
  let mut rev := []
  let mut names := []
  let mut fallback := ""
  let mut contracts := []
  for n in annotations do
    if ["contract","invariant","cover","progress","exchange","commitment","example","history"].contains n.kind then
      names ← insert n names (n.word 1) ()
    if let some cancel := n.find? "cancellation" then
      if let some i := cancel.words.idxOf? "compensate" then
        names ← insert cancel names (cancel.word (i+1)) ()
    match n.kind with
    | "invariant" =>
      discard <| Schema.sharedState m.states n (n.one "tags").names
      for s in (n.one "tags").names do
        let fs ← lookup n m.states s
        let test ← predicate schemas (scope "state" fs) (n.one "expr") [("state",s)]
        let xs := (m.invs.lookup s).getD []
        m := {m with invs := (s, (n.word 1,test) :: xs) :: m.invs}
    | "contract" => if n.has "premise" then contracts := contracts ++ [n]
    | "completeness" =>
      ensure n (!m.complete) "duplicate contracts complete"
      m := {m with complete := true}
      if let some r := n.find? "refusal" then fallback := r.word 1
    | "undo" =>
      ensure n (rev.isEmpty && !annotations.any
        (fun a => ["journal","exchange"].contains a.kind)) "unsupported undo combination"
      for tags in n.all "tags", port in n.all "port" do
        for s in tags.names do
          let k := s ++ "/" ++ port.text
          ensure n (!rev.contains k && (handlers.lookup k).isSome) s!"invalid reversible route {k}"
          rev := k :: rev
    | _ => pure ()
  let refusal := p.word (p.parts.size-2)
  let mut reasons := [refusal]
  let mut routes := []
  for (s,fs) in m.states do
    let events := if (m.timers.lookup s).isSome then m.events ++ [("after",[])] else m.events
    for (e,es) in events do
      let k := s ++ "/" ++ e
      let h := handlers.lookup k
      let handler ← if let some (pat,n) := h then bindHandler m s e pat n else
        pure (Core.Decision.direct p.line (.reject refusal))
      for b in handler.compile yes do
        if let .reject code := b.result then reasons := code :: reasons
      let domain := conj (m.bounds fs (fieldVars "state" fs)) (m.bounds es (fieldVars "event" es))
      routes := routes ++ [Route.mk s e domain handler h.isSome (rev.contains k) []]
  m := {m with routes}
  for c in contracts do m ← attach m c reasons
  -- Check every selector and the common expression scope before the history
  -- search. Covers are observations, so never add them as requirements.
  for c in annotations.filter (·.kind == "cover") do discard <| attach m c reasons
  if fallback != "" then
    ensure unit (reasons.contains fallback) "unknown contract fallback"
    m := {m with routes := m.routes.map fun r =>
      if r.claims.isEmpty && r.event != "after" then
        {r with claims := [{label := "fallback", condition := yes, reason := fallback}]}
      else r}
  return m

end Fox
