import Fox.Migration.Distinguish

/- Bounded exploration of pairs of routes. Conditions retain symbolic
   values from every earlier payload. Only replay can report a difference. -/
namespace Fox.Migration.Paths
open Fox.History Fox.Equivalence Expr Preimage

structure Node where
  owner : String
  left : Ordinary.State
  right : Ordinary.State
  age : Nat
  events : List (Nat × String) := []
  condition : Expr := yes

structure Trial where
  owner : String
  events : List (Nat × String)
  formula : Expr
  next : Option Node
  -- Joint feasibility alone exposes a different answer or clock.
  direct : Bool := false

def Trial.word (t : Trial) (m : Program) (ρ : Assignment) : Distinguish.Word :=
  t.events.mapIdx fun i (age,name) =>
    (age,if name == "after" then .wake else if name == "undo" then .undo else
      .event ⟨name,((m.events.lookup name).getD []).map fun (k,_) =>
        (k,.num ((ρ.lookup (slot i k)).getD 0))⟩)

private def path (p : Node) (s : Record) : History.Path :=
  {state := s, events := p.events.map Prod.snd}

private def enqueue (p : Node) (name : String) (now : Nat) (condition : Expr)
    (next : Option Node) (out : Array Trial) (direct := true) : Array Trial := Id.run do
  if nodes condition > expressionLimit || test condition == no then return out
  let events := p.events ++ [(now,name)]
  let successor := next.map fun n => {n with events,condition}
  return out.push ⟨p.owner,events,condition,successor,direct && next.isNone⟩

private def pair (m n : Program) (c : Change) (p : Node) (name : String) (now : Nat)
    (a b : Preimage.Arm) (rev other : Bool) (out : Array Trial) : Array Trial := Id.run do
  let both := joint p.condition a b
  if test both == no then return out
  match a.answer,b.answer with
  | .reject x,.reject y =>
    if x == y then return out
    return enqueue p name now both none out
  | .commit ..,.commit .. =>
    let l := if name == "undo" then undo p.left else applyResult p.left rev a.answer
    let r := if name == "undo" then undo p.right else applyResult p.right other b.answer
    let keep := p.left.current.tag == l.current.tag
    let sameReset := keep == (p.right.current.tag == r.current.tag)
    let delay := m.timers.lookup l.current.tag
    if rev != other || delay != n.timers.lookup r.current.tag then
      return enqueue p name now both none out
    -- At age zero a reset is invisible. Try one positive reading if
    -- the clock admits it without crossing the current deadline.
    if !sameReset && (now > 0 || m.timers.lookup p.left.current.tag != some 0) then
      return enqueue p name (max 1 now) both none out
    let out := enqueue p name now (conflict c p.condition a b) none out (direct := false)
    if l == p.left && r == p.right then return out
    let next := {p with left := l, right := r, age := if keep then now else 0}
    let condition := conj both (agrees c a.answer b.answer)
    if (path next l.current).excess.isSome || (path next r.current).excess.isSome then return out
    return enqueue p name now condition (some next) out
  | _,_ => return enqueue p name now both none out

-- Distinct refusal reasons or work ports are useful places to look
-- first. This only changes trial order. Identical shapes do not imply
-- agreement about guards, amounts, mapped frames or clocks.
private def observations (r : Route) :=
  r.rules.map fun branch => match branch.result with
    | .reject why => (some why,[])
    | .commit _ ws => (none,ws.map Record.tag)

private def pairedRoutes (m n : Program) (x y : History.Path) :=
  let pairs := (routes m x).filterMap fun r =>
    (n.routes.find? (fun s => s.state == y.state.tag && s.event == r.event)).map (r,·)
  let (changed,rest) := pairs.partition fun (r,s) =>
    r.reversible != s.reversible || observations r != observations s
  changed ++ rest

-- A saved age may already have crossed the deadline. Generate an
-- explicit wake before considering later inputs in the resulting stage.
def expand (m n : Program) (c : Change) (p : Node) (limit : Nat) : Array Trial := Id.run do
  let mut out := #[]
  let timer := m.timers.lookup p.left.current.tag
  let overdue := timer.any (p.age > ·)
  if !overdue && m.runtime.canUndo && !p.left.stack.isEmpty then
    out := pair m n c p "undo" p.age ⟨yes,undoAnswer p.left⟩ ⟨yes,undoAnswer p.right⟩ false false out
  let x := path p p.left.current
  let y := path p p.right.current
  for (r,s) in pairedRoutes m n x y do
    if out.size ≥ limit then break
    let name := r.event
    let mut now := p.age
    if name == "after" then
      let some d := timer | continue
      now := max now (d+1)
    else if overdue then continue
    let right := s.rules.map (specialise n y name s.domain)
    for u in r.rules do
      if out.size ≥ limit then break
      let a := specialise m x name r.domain u
      if a.guard == no then continue
      for b in right do
        if out.size ≥ limit then break
        if b.guard == no then continue
        out := pair m n c p name now a b r.reversible s.reversible out
  return out.take limit

end Fox.Migration.Paths
