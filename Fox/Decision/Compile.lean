import Fox.Decision.Denotation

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

-- These keys cannot be written as Fox identifiers. Resolve tag comparisons
-- separately on each concrete route, including shared contracts.
def withTags (env : Env) (s : String) (e := "") : Env :=
  ("@state",yes,s) :: (if e == "" then env else ("@event",yes,e) :: env)

def Program.fixedEnv (m : Program) (s : String) (env : Env) (n : Node) : Check Env :=
  m.fixed.mapM fun (f,t) => do
    let x ← lookup n env ((if s == "fresh" then "event." else "state.") ++ f)
    ensure n (x.2 == t) s!"missing fixed field {f}"
    return (f,x)

private def bindings (m : Program) (n : Node) (p : String) (env : Env) : Check Env := do
  let mut result := env
  let mut seen := []
  for b in (n.one "bindings").all "binding" do
    let name := b.word 0
    ensure b (!seen.contains name && (p != "state." || (m.fixed.lookup name).isNone))
      s!"invalid repeated or fixed binding {name}"
    seen := name :: seen
    let alias := b.parts.back!.kind
    ensure b (name == alias || (m.fixed.lookup alias).isNone) s!"binding shadows fixed field {alias}"
    result ← insert b result alias (← lookup b env (p ++ name))
  return result

-- Every expansion of a shared handler must give a referenced state field
-- the same nominal type, even if its only use is a comparison with a literal.
private def stateRefs (n : Node) : List String :=
  (Node.fold (α := String × List String) (fun k _ parts =>
    let text := if parts.isEmpty then k else String.join (parts.map Prod.fst)
    let refs := if k == "atom" && text.startsWith "state." && parts.length == 3
      then [(text.drop 6).toString] else parts.flatMap Prod.snd
    (text,refs)) n).2.eraseDups

private def sharedTypes (m : Program) (node : Node) (states : List String) : Check Unit := do
  if states.length < 2 then return
  let refs := stateRefs node
  for f in refs do
    let types ← states.mapM fun s => do lookup node (← lookup node m.states s) f
    ensure node (types.eraseDups.length == 1) s!"inconsistent type of state.{f}"

private def sharedBindings (m : Program) (block : Node) : Check Unit := do
  let pats := block.all "pattern"
  if pats.length < 2 then return
  sharedTypes m block (pats.map (·.word 0))
  let mut expected : Option Fields := none
  for pat in pats do
    let fs ← lookup pat m.states (pat.word 0)
    let names ← ((pat.one "bindings").all "binding").mapM fun b => do
      return (b.parts.back!.kind, ← lookup b fs (b.word 0))
    if let some prev := expected then
      ensure pat (prev.length == names.length && prev.all names.contains)
        "inconsistent bindings in shared state block"
    expected := some names

private def bindHandler (m : Program) (s e : String) (pat src : Node) : Check Core.Decision := do
  let env := withTags (m.env s e) s e
  let fixed ← m.fixedEnv s env src
  let env ← bindings m pat "state." (if s == "fresh" then env else fixed ++ env)
  let env ← bindings m (src.one "input") "event." env
  let commit := fun (n : Node) => do
    let next ← construct m.toSchemaSet m.states env fixed (n.one "record")
    let ws ← (n.all "request").mapM (construct m.toSchemaSet m.sinks env [])
    pure (Result.commit (← Core.Template.read next) (← ws.mapM Core.Template.read))
  if e == "after" then
    ensure src (((src.one "move").arg 0).word 0 != s) "timer must leave its state"
    return .direct src.line (← commit (src.one "move"))
  let b := (src.one "handler").one "body"
  ensure b (!b.has "match") "match outside local profile"
  let mut gates := []
  if let some names := b.find? "names" then
    let mut eligible := yes
    ensure b (names.names.eraseDups == names.names) "repeated matching field"
    for f in names.names do
      let (x,tx) ← lookup b env ("state." ++ f)
      let (y,ty) ← lookup b env ("event." ++ f)
      ensure b (tx == ty) s!"matching incompatible {f}"
      eligible := conj eligible (.op "==" x y)
    gates := [(names.line, ← Core.Guard.read eligible, (b.one "refusal").word 1)]
  let mut guards ← (b.all "expr").mapM fun n => predicate m.toSchemaSet env n >>= Core.Guard.read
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

def claim (m : Program) (c : Node) (s : String) (env : Env) : Check Claim := do
  let q := c.one "premise"
  let o := c.one "outcome"
  let test ← if let some p := q.find? "expr" then predicate m.toSchemaSet env p else pure yes
  let condition := if c.has "within" then conj (m.inv s) test else test
  let base : Claim := { label := c.word 1, condition }
  if o.word 0 == "reject" then return {base with reason := o.word 1}
  if o.word 0 == "not" then
    let forbidden := (o.one "port").text
    let _ ← lookup o m.sinks forbidden
    return {base with forbidden}
  let wc := o.one "requestCheck"
  let work ← if wc.word 0 == "any" then pure none else
    some <$> (wc.all "request").mapM (construct m.toSchemaSet m.sinks env [])
  if let some recNode := o.find? "record" then
    let target ← construct m.toSchemaSet m.states env (← m.fixedEnv s env c) recNode
    return {base with target := target.tag, fields := some target.fields, work}
  let target := o.word 2
  let fs ← lookup o m.states target
  let guarantee ← if let some expr := o.find? "expr" then
    predicate m.toSchemaSet (scope "next" fs ++ env) expr else pure yes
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
  let common := (m.env first.state first.event).filter fun f =>
    selected.all fun r => (m.env r.state r.event).contains f
  if c.kind == "cover" && !c.has "outcome" then
    if let some test := q.find? "expr" then discard <| predicate m.toSchemaSet (withTags common first.state first.event) test
    return m
  let routes ← m.routes.mapM fun r => do
    if !applies r then return r
    let req ← claim m c r.state (withTags common r.state r.event)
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
    sharedBindings m b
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
      sharedTypes m n (n.one "tags").names
      for s in (n.one "tags").names do
        let fs ← lookup n m.states s
        let test ← predicate schemas (withTags (scope "state" fs) s) (n.one "expr")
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
      let domain := conj (m.bounds fs (variables "state" fs)) (m.bounds es (variables "event" es))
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
