import Fox.History.Paths
import Fox.Check.Solver

namespace Fox.Reachability
open Expr History

structure Review where
  warnings : List String := []
  terminals : List String := []
  deriving Inhabited

private def branch (r : Route) (b : Rule) (i : Nat) :=
  s!"branch {i+1} of {r.title} (line {b.line})"

-- A commit can reach only its declared target. This inexpensive fixed point
-- also rules out disconnected cycles when payload exploration hits a limit.
private def connected (m : Program) := Id.run do
  let mut tags := ["fresh"]
  for _ in [:m.states.length] do
    let before := tags.length
    for r in m.routes do
      if !tags.contains r.state then continue
      for b in r.rules do
        if let .commit t _ := b.result then
          unless tags.contains t.tag do tags := t.tag :: tags
    if tags.length == before then break
  return tags

private def targets (m : Program) : Table (List String) := Id.run do
  let mut ts := m.states.map fun (s,_) => ("state " ++ s,[s])
  for r in m.routes do
    if r.explicit then
      for b in r.rules, i in [:r.rules.length] do
        ts := (branch r b i,[r.state]) :: ts
  for label in (VC.premises m).map Prod.fst |>.eraseDups do
    let rs := m.routes.filter fun r => r.claims.any (·.label == label)
    ts := ("contract " ++ label,rs.map (·.state)) :: ts
  return ts.reverse

private structure Probe where
  query : Query
  next : Option Path := none
  follow : Bool := true

private def probes (m : Program) (p : Path) (seen : List String) : Array Probe := Id.run do
  let mut ps := #[]
  for r in routes m p do
    let env := bindings m p r.event
    let test := fun x => conj p.condition ((conj r.domain x).subst env)
    for c in r.claims do
      let label := "contract " ++ c.label
      if c.label != "fallback" && !seen.contains label then
        ps := ps.push {query := ⟨label,test c.condition,true⟩}
    if !r.explicit then continue
    for b in r.rules, i in [:r.rules.length] do
      let label := branch r b i
      if VC.commits b || !seen.contains label then
        let query : Query := ⟨label,test b.enabled,true⟩
        let next := advance m p r b
        if let some q := next then
          if p.state.tag == q.state.tag && q.state.fields.any (fun (_,x) => !ground x) then
            -- A successful no-op still witnesses a branch and counts
            -- as a commit, even if it is the only possible outcome.
            if !seen.contains label then ps := ps.push ⟨query,next,false⟩
            let formula := conj query.formula (changed p.state q.state)
            ps := ps.push {query := {query with formula},next}
            continue
        ps := ps.push {query,next}
  return ps

private def conjuncts : Expr → List Expr
  | .op .both x y => conjuncts x ++ conjuncts y
  | x => [x]

-- Past inputs are existential in reachability. If an equality pins a
-- discarded input to a variable or literal, substitute it in every other
-- conjunct. Never eliminate a variable still used by the current record.
private def binding (live : List String) : Expr → Expr → Option (String × Expr)
  | .var k, x@(.var _) | .var k, x@(.num _) =>
    if live.contains k || x == .var k then none else some (k,x)
  | _, _ => none

private def projected (p : Path) : List Expr := Id.run do
  let live := p.state.fields.flatMap (·.2.names)
  let mut terms := conjuncts p.condition
  for _ in [:terms.length] do
    let some eq := terms.findSome? (fun
      | .op (.cmp .eq) x y => (binding live x y).or (binding live y x)
      | _ => none) | break
    terms := terms.map (·.subst [eq])
  return (terms.filter fun x => match x with
    | .op (.cmp .eq) a b => a != b && !ground x
    | _ => !ground x).eraseDups

-- Use projection only as a cache key after a satisfying prefix. Keep the
-- original path for each representative so every probe checks its full guard.
private def search (ask : Ask) (m : Program) (goals : List String) (limit : Nat) :
    IO (List String × Bool) := do
  let mut seen := ["state fresh"]
  let mut known : List (Record × List Expr) := [(⟨"fresh",[]⟩,[])]
  let mut frontier : Array Path := #[{}]
  let mut count := 0
  while !frontier.isEmpty && !goals.all seen.contains do
    let mut batch := #[]
    for p in frontier do
      if p.excess.isSome then return (seen,false)
      let xs := probes m p seen
      count := count + xs.size
      if count > limit then return (seen,false)
      batch := batch ++ xs
    let result ← ask (batch.map Probe.query)
    frontier := #[]
    for f in result, probe in batch do
      if !f.sat then continue
      unless seen.contains f.query.label do seen := f.query.label :: seen
      let some next := probe.next | continue
      let source := "commit " ++ next.tags.headD "fresh"
      unless seen.contains source do seen := source :: seen
      let tag := "state " ++ next.state.tag
      unless seen.contains tag do seen := tag :: seen
      if !probe.follow then continue
      let closed := next.state.fields.all (fun (_,x) => ground x)
      let p : Path := if closed then {state := next.state.evaluate []}
                      else {next.share with work := []}
      let key := (p.state, if closed then [] else projected p)
      if known.contains key then continue
      known := key :: known
      frontier := frontier.push p
  return (seen,true)

def inspect (m : Program) (limit := 2000) (ask : Ask := solveHistory) : IO Review := do
  let tags := connected m
  let ts := targets m
  let possible := ts.filter fun (_,ss) => ss.any tags.contains
  let (seen,closed) ← search ask m (possible.map Prod.fst) limit
  let journal := m.annotations.any (·.kind == "journal")
  let mut warnings := []
  let mut unknown := []
  for (label,ss) in ts do
    if seen.contains label then continue
    if !ss.any tags.contains || (closed && !journal) then
      warnings := s!"unreachable from fresh, {label}" :: warnings
    else unknown := label :: unknown
  unless unknown.isEmpty do
    let reason := if journal then "journal corrections may change payloads"
      else "search stopped before exhausting the reachable paths"
    warnings := s!"reachability inconclusive ({reason}) for {String.intercalate ", " unknown.reverse}" :: warnings
  let mut terminals := []
  for (s,_) in m.states do
    if !seen.contains ("state " ++ s) || seen.contains ("commit " ++ s) then continue
    let hasCommit := m.routes.any (fun r => r.state == s && r.rules.any VC.commits)
    if hasCommit && (!closed || journal) then continue
    if hasCommit then
      warnings := s!"state {s} can be reached but no ordinary decision or expiry can commit there" :: warnings
    terminals := terminals ++ [s]
  return ⟨warnings.reverse,terminals⟩

end Fox.Reachability
