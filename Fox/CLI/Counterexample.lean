import Fox.Migration.Accelerate
import Fox.CLI.Diff.Search
import Fox.History.Paths

/- A model proposes one sequence of inputs. Failure, exhaustion or an
   empty search cannot turn a failed proof into approval. -/
namespace Fox.CLI.Counterexample
open Lean (toJson Json)
open Fox.Migration Diff.Execution

structure Search where
  queries : Nat := 0
  depth : Nat := 0
  attempts : Nat := 0
  failed : Bool := false
  found : Option (String × Json) := none
  loopQueries : Nat := 0
  refinements : Nat := 0
  repeated : Nat := 0
  expanded : Nat := 0

def Search.summary (s : Search) := Json.mkObj ([
  ("method",toJson "symbolic paths"), ("queries",toJson s.queries),
  ("maxQueries",toJson maxNodes), ("depthTried",toJson s.depth),
  ("maxSteps",toJson maxSteps), ("solverFailed",toJson s.failed)] ++
  (if s.loopQueries == 0 then [] else [
    ("loopQueries",toJson s.loopQueries), ("refinements",toJson s.refinements),
    ("maxExpandedSteps",toJson Accelerate.maxCalls),
    ("maxReversibleRun",toJson Accelerate.maxReversible)]) ++
  (if s.repeated == 0 then [] else [
    ("repeatedSteps",toJson s.repeated), ("expandedSteps",toJson s.expanded)]))

private abbrev Explore := StateT Search IO
private abbrev Verify := String → Distinguish.Word → Option Json

private def Search.stopped (s : Search) (remaining : Nat) :=
  s.failed || s.found.isSome || s.queries ≥ maxNodes || s.attempts ≥ remaining

private def solveBatch (ask : Ask) (qs : Array Query) (loop : Bool) :
    Explore (Option (Array Finding)) := do
  if (← get).queries + qs.size > maxNodes then return none
  modify fun s => {s with
    queries := s.queries + qs.size,
    loopQueries := s.loopQueries + if loop then qs.size else 0}
  let answers ← try ask qs catch _ => pure #[]
  if answers.size != qs.size then
    modify fun s => {s with failed := true}
    return none
  for q in qs, a in answers do
    if a.sat && !q.formula.holds a.values then
      modify fun s => {s with failed := true}
      return none
  return some answers

private def replay (verify : Verify) (owner : String) (word : Distinguish.Word)
    (repeated := 0) : Explore Unit := do
  modify fun s => {s with attempts := s.attempts+1}
  if let some proof := verify owner word then
    modify fun s => {s with found := some (owner,proof), repeated, expanded := word.length}

private def counted (m : Program) (verify : Verify) (ask : Ask) (span : Accelerate.Span)
    (t : Paths.Trial) (values : Assignment) : Explore Unit := do
  let mut formula := t.formula
  let mut model := values
  let mut low := 2
  -- Bisect a feasible count for a shorter explanation. A failed
  -- intermediate check adds necessary conditions to the full query.
  for _ in [:maxNodes] do
    let k := (Iteration.count.val model).toNat
    if k < 2 || k > span.limit || k > Accelerate.maxCalls then return
    let bad := Iteration.firstBad span.body model k
    let mid := (low + k) / 2
    let mut next := formula
    if let some j := bad then
      formula := Expr.conj formula (Iteration.cut span.body j (k-1-j))
      next := formula
    else
      next := Expr.conj formula (.op "<=" Iteration.count (.num mid))
    if (bad.isNone && k ≤ low) || (← get).queries ≥ maxNodes ||
        History.nodes next > History.expressionLimit then
      if bad.isNone then
        let some word := Accelerate.expand (t.word m model) span.slot k | return
        replay verify t.owner word k
      return
    if bad.isSome then modify fun s => {s with refinements := s.refinements+1}
    let some answers ← solveBatch ask #[⟨"migration count",next,true⟩] true | return
    let some a := answers[0]? | return
    if a.sat then model := a.values
    else if bad.isSome then return
    else low := mid+1

private abbrev Marked (α : Type) := Option Accelerate.Span × α

-- Divide a level's allowance between live prefixes so one broad port
-- cannot take the entire budget before a second case gets a turn.
private def level (m n : Program) (c : Preimage.Change) (ps : Array (Marked Paths.Node))
    (budget : Nat) : Array (Marked Paths.Trial) := Id.run do
  let mut out := #[]
  for (span,p) in ps, i in [:ps.size] do
    if out.size ≥ budget then break
    let share := max 1 ((budget - out.size) / (ps.size - i))
    for t in Paths.expand m n c p share do
      let mut formula := t.formula
      if span.isSome then
        let cap := Accelerate.maxCalls + 1 - t.events.length
        formula := Expr.conj formula (.op "<=" Iteration.count (.num cap))
        if History.nodes formula > History.expressionLimit then continue
      out := out.push (span,{t with formula})
  return out

private def explore (m n : Program) (c : Preimage.Change) (roots : Array Paths.Node)
    (remaining : Nat) (verify : Verify) (ask : Ask) : Explore Unit := do
  let mut seeds := #[]
  let mut frontier : Array (Marked Paths.Node) := roots.map (none,·)
  for loop in [false,true] do
    if (← get).stopped remaining then return
    if loop then frontier := #[]
    for depth in [:maxSteps] do
      if (← get).stopped remaining then return
      if loop then
        -- A counted call occupies one slot. Short prefixes go first.
        for (span,p) in seeds do
          if p.events.length == depth then frontier := frontier.push (some span,p)
        if frontier.isEmpty then continue
      else
        if frontier.isEmpty then break
        for (_,p) in frontier do
          if seeds.size ≥ maxNodes then break
          seeds := seeds ++ Accelerate.seeds m n c p maxSteps (maxNodes - seeds.size)
      -- Save a quarter of the questions for counts when there is a
      -- candidate. Otherwise ordinary paths retain the full budget.
      let quota := if loop || seeds.isEmpty then maxNodes else maxNodes * 3 / 4
      let budget := quota - (← get).queries
      if budget == 0 then break
      let jobs := level m n c frontier budget
      frontier := #[]
      if jobs.isEmpty then continue
      modify fun s => {s with depth := max s.depth (depth+1)}
      let queries := jobs.map fun (_,t) => Query.mk "migration path" t.formula true
      let some answers ← solveBatch ask queries loop | return
      for (span,t) in jobs, f in answers do
        if !f.sat then continue
        if let some next := t.next then
          if next.events.length < maxSteps then frontier := frontier.push (span,next)
        else
          if (← get).attempts ≥ remaining then return
          match span with
          | none => replay verify t.owner (t.word m f.values)
          | some run => counted m verify ask run t f.values
          if (← get).failed || (← get).found.isSome then return

def search (m n : Program) (c : Preimage.Change) (roots : Array Paths.Node)
    (remaining : Nat) (verify : Verify) (ask : Ask := solveHistory) : IO Search := do
  return (← (explore m n c roots remaining verify ask).run {}).2

end Fox.CLI.Counterexample
