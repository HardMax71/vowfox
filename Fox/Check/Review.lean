import Fox.Check.Plan
import Fox.History.Paths
import Fox.Decision.Resolve

/- Decision tables are derived from bound rules and premises. They are
   diagnostic views. Their optional coverage probes are deliberately kept
   separate from the query transcript consumed by the proof generator. -/
namespace Fox.Review
open Expr

def failureStatus (message : String) : String :=
  -- Classify the diagnostic, excluding copied user text in trace excerpts.
  let headline := (message.splitOn "\n").headD ""
  if headline.startsWith "inconclusive:" || message.contains "\n  inconclusive: failure trace" ||
     ["Lean did not certify", "outside local profile",
      "unsupported ", "only Int, key and instant", "requires an adapter",
      "incomplete induction evidence", "incomplete path", "extra path evidence"].any (headline.contains ·) then
    "inconclusive"
  else if ["counterexample", "no witness", "unreachable", "indefinite silence",
           "example mismatch", "failed ", "exceeded", "forbidden combination",
           "too many requests", "unexpected expiry observation",
           "internal refusal", "internal delivery", "infinite internal cascade", "overdue participant",
           "capacity blocks expiry"].any (headline.contains ·) then "failed"
  else "rejected"

def expr : Expr → String
  | .truth b => if b then "true" else "false"
  | .num x => toString x
  | .var x =>
    match x.splitOn "_" with
    | side :: field :: rest => side ++ "." ++ String.intercalate "_" (field :: rest)
    | _ => x
  | .choose p x y => s!"(if {expr p} then {expr x} else {expr y})"
  | .op "not" x _ => s!"not {expr x}"
  | .op symbol x y =>
    if roundings.contains symbol then s!"{symbol}({expr x} / {expr y})" else s!"({expr x} {symbol} {expr y})"

private def fields (vs : Values) : String :=
  if vs.isEmpty then "" else
    "(" ++ String.intercalate ", " (vs.map fun (name,v) => s!"{name} = {expr v}") ++ ")"

private def record (r : Record) := r.tag ++ fields r.fields

private def decision : Answer → String
  | .reject reason => "reject " ++ reason
  | .commit t _ => "commit " ++ record t

private def work (a : Answer) :=
  if a.work.isEmpty then "none" else String.intercalate ", " (a.work.map record)

def stage (unit : Node) (r : Route) (b : Rule) (index : Nat) : String × Nat := Id.run do
  let p := unit.one "process"
  if !r.explicit then return ("process default",(p.one "otherwise").line)
  if r.event == "after" then return ("expiry",b.line)
  let routes := if r.state == "fresh" then p.all "start" else
    ((p.all "block").filter (fun block =>
      (block.all "pattern").any (·.word 0 == r.state))).flatMap (·.all "route")
  let some route := routes.find? (fun n =>
    ((n.find? "input").any fun input => (input.one "port").text == r.event))
    | return ("handler",b.line)
  let body := (route.one "handler").one "body"
  let gates := (if body.has "matching" then ["matching"] else []) ++
    (if body.has "require" then ["require"] else [])
  if let some origin := gates[index]? then return (origin,b.line)
  if body.has "when" then
    if let some start := (body.all "when")[index - gates.length]? then
      return ("when",start.line)
    return ("else",b.line)
  return ("handler",b.line)

def contractLine (m : Program) (name : String) : Option Nat :=
  let decl := m.annotations.find? fun a =>
    if name == "fallback" then a.kind == "completeness"
    else a.kind == "contract" && a.word 1 == name
  decl.map Node.line

private def claimName (m : Program) (c : Claim) : String :=
  let name := if c.label == "fallback" then "contract fallback" else c.label
  let note := if c.exact then "" else " (partial)"
  let line := ((contractLine m c.label).map fun n => s!" L{n}").getD ""
  name ++ note ++ line

def protection (cs : List Claim) :=
  if cs.any Claim.exact then "exact" else if cs.isEmpty then "missing" else "partial"

private def contracts (m : Program) (cs : List Claim) : String :=
  if cs.isEmpty then "none" else String.intercalate ", " (cs.map (claimName m))

private def trigger (m : Program) (r : Route) :=
  if r.event == "after" then s!"after {(m.timers.lookup r.state).getD 0} ms" else r.event

-- The solver omits unused keys. A zero representative is always admitted
-- for a key. Numeric fields are constrained by the route's full domain.
private def typed (m : Program) (r : Route) (env : Assignment) : String :=
  let values := (m.env r.state r.event).map fun (name,v,t) => s!"{name} ({t}) = {v.val env}"
  if values.isEmpty then "no fields" else String.intercalate ", " values

private def observed (m : Program) (unit : Node) (r : Route) (env : Assignment) : String :=
  let choices := r.rules.zipIdx.filterMap fun (b,i) =>
    if !b.enabled.holds env then none else
    let (why,line) := stage unit r b i
    let d := evaluateAnswer env b.result
    some s!"{decision d}, requests {work d} ({why} L{line})"
  let actual := if !choices.isEmpty then String.intercalate " and " choices else
    let lines := r.rules.map (fun b => s!"L{b.line}")
    "no enabled decision among " ++ String.intercalate ", " lines
  let applies := r.claims.filter (·.condition.holds env)
  let kind := protection applies
  let scope := if kind == "exact" then "exact claim applies" else kind ++ " protection"
  s!"{typed m r env}\n    {actual}\n    {scope}, contracts {contracts m applies}"

def diagnose (m : Program) (unit : Node) (f : Finding) : String := Id.run do
  let label := f.query.label
  let p := unit.one "process"
  let mut result := f.describe
  if label == "opening commit" || label.startsWith "inhabited " then
    result := result ++ s!" (process L{p.line})"
  for a in m.annotations do
    if ["contract", "commitment", "exchange", "invariant", "journal"].contains a.kind &&
       (label == "applicable " ++ a.word 1 || label.endsWith (" " ++ a.kind ++ " " ++ a.word 1) ||
        label.startsWith (a.kind ++ " " ++ a.word 1 ++ " ")) ||
       (a.kind == "completeness" && label.endsWith " contract gap") then
      result := result ++ s!" ({a.kind} L{a.line})"
  let some r := m.routes.find? (fun r => label.startsWith (r.title ++ " ")) | return result
  if !f.sat then return result
  return result ++ "\n    typed input, reachability unchecked, " ++ observed m unit r f.values

structure Gap where
  route : Route
  kind : String
  env : Assignment

-- A route can have both partial and missing regions. Restrict probes
-- to typed inputs, including those outside invariants unless a claim
-- explicitly includes an invariant premise.
def gaps (m : Program) (ask : Ask := solve) : IO (List Gap) := do
  if m.complete then return []  -- the regular obligation list already excluded gaps
  let mut probes := #[]
  for r in m.routes do
    if r.claims.any (fun c => c.exact && c.condition == yes) then continue
    let weak := someOf ((r.claims.filter (!·.exact)).map Claim.condition)
    if weak != no then
      probes := probes.push (r,"partial",VC.exclude r "partial protection" (conj (not' r.coverage) weak))
    probes := probes.push (r,"missing",VC.exclude r "missing protection" (not' (disj r.coverage weak)))
  if probes.isEmpty then return []
  let results ← ask (probes.map (·.2.2))
  let mut found := #[]
  for (r,kind,_) in probes, f in results do
    if f.sat then found := found.push (Gap.mk r kind f.values)
  return found.toList

def failures (m : Program) (bad : Array Finding) (renderIssue : Finding → α) : IO (Array α) := do
  let mut messages := bad.map renderIssue
  -- Completeness has a single exclusion per route. If it fails, one
  -- counterexample can hide the other kind of gap on the same route.
  let mixed := m.routes.filter fun r => r.claims.any (!·.exact) &&
    bad.any (·.query.label == r.title ++ " contract gap")
  unless mixed.isEmpty do
    for hole in ← gaps {m with routes := mixed, complete := false} do
      let label := hole.route.title ++ " contract gap"
      if bad.any (fun f => f.query.label == label &&
          protection (hole.route.claims.filter (·.condition.holds f.values)) == hole.kind) then continue
      let query := VC.exclude hole.route "contract gap" (not' hole.route.coverage)
      messages := messages.push (renderIssue ⟨query, true, hole.env⟩)
  return messages

def summary (m : Program) (holes : List Gap) : String :=
  let n := m.routes.length
  let partialCount := holes.countP (·.kind == "partial")
  let missing := holes.countP (·.kind == "missing")
  let whole := n - (holes.map (·.route.title)).eraseDups.length
  let scope := if !m.annotations.any (·.kind == "contract") then "no written contracts, "
    else if !m.annotations.any (fun c => c.kind == "contract" && c.has "premise") then
      "no written step contracts, " else if !holes.isEmpty then "partial specification, " else ""
  let mixed := if whole + partialCount + missing > n then " (counts overlap)" else ""
  s!"{scope}{whole}/{n} routes fully exact, {partialCount} with partial inputs, {missing} with missing protection{mixed}"

private structure Row where
  route : Route
  branch : Rule
  index : Nat
  condition : Expr
  claims : List Claim := []
  deriving Inhabited

-- Split only on predicates whose values are not already known. Batch
-- all sibling tests at a given depth and discard unsatisfiable cells.
private def rows (m : Program) : IO (Array Row) := do
  let mut cells := m.routes.toArray.flatMap fun r =>
    r.rules.toArray.mapIdx fun i b => Row.mk r b i b.enabled []
  let rounds := m.routes.foldl (fun k r => max k r.claims.length) 0
  for i in [:rounds] do
    let mut pending := #[]
    let mut indices := #[]
    let mut choices := #[]
    for cell in cells do
      let some c := cell.route.claims[i]? | choices := choices.push cell; continue
      let pos := {cell with claims := cell.claims ++ [c]}
      if c.condition == yes then
        choices := choices.push pos
        continue
      indices := indices.push (choices.size,cell.condition)
      for candidate in [{pos with condition := conj cell.condition c.condition},
                        {cell with condition := conj cell.condition (not' c.condition)}] do
        pending := pending.push (VC.exclude cell.route "review row" candidate.condition)
        choices := choices.push candidate
    if pending.isEmpty then
      cells := choices
    else
      let answers ← solve pending
      let mut kept := Array.replicate choices.size true
      for (j,prior) in indices, k in [:indices.size] do
        let pos := answers[2*k]!.sat
        let neg := answers[2*k+1]!.sat
        unless pos || neg do
          throw <| IO.userError s!"inconclusive: empty split of feasible row {choices[j]!.route.title}"
        -- When an entire row implies or excludes the claim, retain its
        -- original guard instead of printing redundant copies of the test.
        if pos != neg then
          let selected := if pos then j else j+1
          choices := choices.set! selected {choices[selected]! with condition := prior}
          kept := kept.set! (if pos then j+1 else j) false
      cells := (choices.mapIdx fun j c => if kept[j]! then some c else none).filterMap id
  return cells

private def renderRow (unit : Node) (m : Program) (row : Row) : String :=
  let r := row.route
  let a := row.branch.result
  let (origin,line) := stage unit r row.branch row.index
  let applies := contracts m row.claims
  let undo := match a with
    | .commit .. => if r.reversible then " (reversible)" else ""
    | .reject _ => ""
  s!"| {r.state} | {trigger m r} | {expr row.condition} | {decision a}{undo} | {work a} | {protection row.claims} | {applies} | {origin} L{line} |"

private def describeType : Domain → String
  | .key => "key"
  | .number lo hi => s!"integer {lo} through {hi}"
  | .instant => "instant in milliseconds from 0 through 9223372036854775807"

private def domain (schema : Schema) : List String := schema.map fun (tag,fs) =>
  if fs.isEmpty then tag else
    tag ++ "(" ++ String.intercalate ", " (fs.map fun (f,t) => f ++ " " ++ t) ++ ")"

def sourceBlock (s : String) := String.intercalate "\n" ((s.splitOn "\n").map ("    " ++ ·))

def traceError (snapshot : Snapshot) (m : Program) (message : String) : String := Id.run do
  let "line" :: atLine :: _ := message.splitOn " " | return message
  let some i := (atLine.dropEnd 1).toString.toNat? | return message
  let some a := m.annotations.reverse.find? (·.line ≤ i) | return message
  if !["example","history"].contains a.kind then return message
  let lines := ((snapshot.source.splitOn "\n").drop (a.line-1)).take (i+1-a.line)
  return message ++ s!"\n  {a.kind} {a.word 1} through L{i}\n" ++ sourceBlock (String.intercalate "\n" lines)

private def replayTrace (m : Program) (events : List String) (env : Assignment)
    (goal : Option History.Goal := none) : Check String := do
  let mut prior : Record := {tag := "fresh"}
  let mut steps := #[]
  for (tag,i) in events.zipIdx do
    let payload := ((m.events.lookup tag).getD []).map fun (name,_) =>
      (name, Expr.num ((env.lookup (History.slot i name)).getD 0))
    let input := Record.mk tag payload
    let answer ← decideStep m prior input
    let route ← m.route prior.tag tag
    let event := if tag == "after" then trigger m route else record input
    let values := prior.assignment "state" ++ input.assignment "event"
    let some b := route.rules.find? (·.enabled.holds values) | throw s!"no branch for {route.title}"
    let origin := if route.explicit then s!"L{b.line}" else "process default"
    steps := steps.push s!"{record prior} + {event} -> {decision answer}, requests {work answer} ({origin})"
    if let some g := if i+1 == events.length then goal else none then
      unless prior.tag == g.state && g.test.holds values &&
          g.outcome.all (fun c => (c.met answer).holds values) do
        throw s!"cover outcome mismatch for {g.name}"
    else
      let .commit next _ := answer | throw s!"refused prefix at {event}"
      prior := next
  return String.intercalate "\n" steps.toList

def historyContext (m : Program) (p : History.Path) (env : Assignment) : String :=
  if p.events.isEmpty then "\n  at fresh"
  else match replayTrace m p.events env with
    | .ok steps => "\n  reachable prefix from fresh\n" ++ sourceBlock steps
    | .error why => "\n  inconclusive: failure trace did not replay, " ++ why

-- Reconstruct the path attached to a winning probe. A validated solver
-- model must also replay as concrete decisions from fresh.
def coverTraces (m : Program) (xs : List Exchange) (checks : Array Finding) :
    Check (Table String) := do
  if !m.annotations.any (·.kind == "cover") then return []
  let (policy,transcript) ← replayPaths m xs (checks.toList.map Finding.sat)
  let hits := checks.filter fun f => f.sat && policy.covers.contains f.query.label
  let mut traces : Table String := []
  let mut paths : List History.Path := [{}]
  let searchPolicy := if transcript.inductiveSearch m policy then History.witnesses policy else policy
  for round in transcript.rounds do
    for path in paths do
      for goal in policy.goals do
        if goal.state != path.state.tag || (traces.lookup goal.name).isSome then continue
        let route ← m.route goal.state goal.event
        for b in route.rules do
          let probe := History.probe m path goal route b
          let some hit := hits.find? (·.query == probe) | continue
          let steps ← replayTrace m (path.events ++ [goal.event]) hit.values goal
          traces := (goal.name,steps) :: traces
          break
    if traces.length == policy.covers.length then return traces.reverse
    paths := History.frontier m searchPolicy paths round
  throw "incomplete cover evidence"

private def additionalChecks (m : Program) : List String := m.annotations.filterMap fun a =>
  let item (name question : String) := some s!"| L{a.line} | {name} | {question} |"
  match a.kind with
  | "contract" => if a.has "per" then
      let noun := if a.word 7 == "1" then "request" else "requests"
      item (a.word 1) s!"At most {a.word 7} {noun} for {(a.one "port").text} per case"
    else none
  | "commitment" => item (a.word 1) "Commitment lifecycle and evidence on each typed decision"
  | "exchange" => item (a.word 1) "Request and reply correlation, including attempt key reuse"
  | "journal" => item (a.word 1) "Balance and invariant preservation for accepted adjustments"
  | "invariant" => item (a.word 1) "Feasibility and preservation from valid prior records"
  | "undo" => item "Undo" "No outward work or timer change on reversible commits"
  | "example" => item (a.word 1) "One example replayed"
  | "history" => item (a.word 1) "One journal history replayed"
  | _ => none

def render (snapshot : Snapshot) (m : Program) (holes : List Gap) (proved : Bool)
    (examples histories paths formulas : Nat) (traces : Table String) : IO String := do
  let (unit,libs) ← IO.ofExcept snapshot.trees
  let cells ← rows m
  let baseName := m.name.replace "." "_"
  let status := if proved then s!"Lean checked the [generated certificate]({baseName}.lean)."
    else "Lean evaluated closed history formulas and checked witnesses. Exclusions from Z3 are trusted."
  let count (n : Nat) (one many : String) := s!"{n} {if n == 1 then one else many}"
  let questions := count formulas "formula" "formulas"
  let prefixes := count paths "symbolic prefix" "symbolic prefixes"
  let samples := count examples "example" "examples"
  let posts := count histories "journal history" "journal histories"
  let domains := m.types.map fun (name,ty) => name ++ " (" ++ describeType ty ++ ")"
  let mut sections := #[
    "# " ++ m.name ++ " decision review",
    status ++ s!" The run covered [{questions}]({baseName}.smt2), {prefixes}, {samples} and {posts}.",
    "Step coverage — " ++ summary m holes ++ ".",
    "## Scope",
    "Rows cover typed inputs. A row can describe a state that cannot be reached from fresh. Key numbers stand for identities. Equal numbers within a key type denote the same identity.",
    "Types — " ++ String.intercalate ", " domains,
    "States — " ++ String.intercalate ", " (domain m.states),
    "Events — " ++ String.intercalate ", " (domain m.events),
    (if m.sinks.isEmpty then "No outward requests declared." else
      "Requests — " ++ String.intercalate ", " (domain m.sinks)),
    (if m.timers.isEmpty then "No timers declared." else
      "A timer expires only after its full duration has elapsed. At equality the event can still win. An overdue expiry runs before the event."),
    "## Decisions",
    "Requests appear in emission order. Contracts on the same row all apply. L numbers refer to the module below. Lean rechecks the coverage probes in a proof. Row splits are for display only.",
    String.intercalate "\n" (["| Prior | Input | Effective condition | Answer | Ordered requests | Protection | Contracts | Origin |",
      "| --- | --- | --- | --- | --- | --- | --- | --- |"] ++ cells.toList.map (renderRow unit m))]
  if !holes.isEmpty then
    sections := sections.push "## Examples of uncovered inputs"
    for gap in holes do
      let obs := observed m unit gap.route gap.env
      sections := sections.push (gap.route.title ++ "\n\n" ++ sourceBlock obs)
  if !traces.isEmpty then
    sections := sections.push "## Reachable covers"
    for (name,trace) in traces do
      let c := m.annotations.find? fun a => a.kind == "cover" && a.word 1 == name
      let loc := (c.map fun a => s!" L{a.line}").getD ""
      sections := sections.push (name ++ loc ++ "\n\n" ++ sourceBlock trace)
  let extras := additionalChecks m
  if !extras.isEmpty then
    sections := sections.push "## Other checks that passed"
      |>.push (String.intercalate "\n" (["| Source | Name | Scope |", "| --- | --- | --- |"] ++ extras))
  let claims := m.annotations.filter (·.kind == "progress")
  if !claims.isEmpty then
    sections := sections.push "## Progress assumptions"
    for c in claims do
      let events := (c.all "assumption").map Node.text
      let scope := if events.isEmpty then "with no delivery assumptions"
                   else "assuming " ++ String.intercalate ", " events
      let states := (c.all "tags").map fun ts => String.intercalate " or " ts.names
      sections := sections.push s!"{c.word 1} from {states[0]!} eventually reaches {states[1]!} {scope}."
  sections := sections.push "## Module snapshot" |>.push (sourceBlock snapshot.source)
  for lib in libs, src in snapshot.libraries do
    sections := sections.push ("## Dependency " ++ (lib.arg 1).text) |>.push (sourceBlock src)
  return String.intercalate "\n\n" sections.toList ++ "\n"

end Fox.Review
