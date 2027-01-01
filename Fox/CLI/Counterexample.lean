import Fox.Migration.RunPair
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
  declined : Nat := 0
  noSchedule : Nat := 0
  clockUnknown : Nat := 0
  found : Option (String × Json) := none
  loopQueries : Nat := 0
  pairQueries : Nat := 0
  secondRun : Nat := 0
  refinements : Nat := 0
  repeated : Nat := 0
  expanded : Nat := 0

def Search.summary (s : Search) := Json.mkObj ([
  ("method",toJson "symbolic paths"), ("queries",toJson s.queries),
  ("maxQueries",toJson maxNodes), ("depthTried",toJson s.depth),
  ("ordinaryQueries",toJson (s.queries-s.loopQueries)), ("replayDeclined",toJson s.declined),
  ("maxSteps",toJson maxSteps), ("solverFailed",toJson s.failed)] ++
  (if s.noSchedule == 0 && s.clockUnknown == 0 then [] else [
    ("noSchedule",toJson s.noSchedule),("clockUnknown",toJson s.clockUnknown)]) ++
  (if s.loopQueries == 0 then [] else [
    ("loopQueries",toJson s.loopQueries), ("refinements",toJson s.refinements),
    ("maxExpandedSteps",toJson Accelerate.maxCalls),
    ("maxReversibleRun",toJson Accelerate.maxReversible)]) ++
  (if s.pairQueries == 0 then [] else [("pairQueries",toJson s.pairQueries)]) ++
  (if s.secondRun > 0 then [("repeatedRuns",toJson [s.repeated,s.secondRun]),
      ("expandedSteps",toJson s.expanded)]
    else if s.repeated == 0 then [] else [
    ("repeatedSteps",toJson s.repeated), ("expandedSteps",toJson s.expanded)]))

private abbrev Explore := StateT Search IO
private abbrev Verify := String → Distinguish.Word → Except Timing.Failure Json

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
    (repeated := 0) (secondRun := 0) : Explore Unit := do
  modify fun s => {s with attempts := s.attempts+1}
  match verify owner word with
  | .ok proof =>
    modify fun s => {s with found := some (owner,proof), repeated, secondRun, expanded := word.length}
  | .error .noSchedule => modify fun s => {s with noSchedule := s.noSchedule+1}
  | .error .unknown => modify fun s => {s with clockUnknown := s.clockUnknown+1}
  | .error .replay => modify fun s => {s with declined := s.declined+1}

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
      next := Expr.conj formula (.op (.cmp .le) Iteration.count (.num mid))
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
    -- Inspect a bounded number of alternatives before taking a share.
    -- Otherwise a later refusal can lose its slot to an earlier successor.
    let look := min 16 (Equivalence.edgeLimit / ps.size)
    let choices := Paths.expand m n c p (max share look)
    let selected := if choices.size ≤ share then choices else
      ((choices.filter (·.direct)) ++ choices.filter (!·.direct)).take share
    for t in selected do
      let mut formula := t.formula
      if span.isSome then
        let cap := Accelerate.maxCalls + 1 - t.events.length
        formula := Expr.conj formula (.op (.cmp .le) Iteration.count (.num cap))
        if History.nodes formula > History.expressionLimit then continue
      out := out.push (span,{t with formula})
  return out

private def advance (m : Program) (jobs : Array (Marked Paths.Trial))
    (depth remaining : Nat) (verify : Verify) (ask : Ask) (loop : Bool) :
    Explore (Array (Marked Paths.Node)) := do
  let mut out := #[]
  if jobs.isEmpty then return out
  modify fun s => {s with depth := max s.depth depth}
  let queries := jobs.map fun (_,t) => Query.mk "migration path" t.formula true
  let some answers ← solveBatch ask queries loop | return out
  for (span,t) in jobs, f in answers do
    if !f.sat then continue
    if let some next := t.next then
      if next.events.length < maxSteps then out := out.push (span,next)
    else
      if (← get).attempts ≥ remaining then return out
      match span with
      | none => replay verify t.owner (t.word m f.values)
      | some run => counted m verify ask run t f.values
      if (← get).failed || (← get).found.isSome then return out
  return out

-- Give at most 32 of the existing questions to adjacent translations.
-- First try a single run at this depth. Only its new seeds can form pairs.
private def adjacent (m n : Program) (c : Preimage.Change)
    (seeds : Array (Accelerate.Span × Paths.Node)) (depth remaining budget : Nat)
    (verify : Verify) (ask : Ask) : Explore Unit := do
  let s ← get
  let limit := min (32-s.pairQueries) (min budget (maxNodes-s.queries))
  if s.stopped remaining || limit == 0 || depth+2 > maxSteps then return
  let mut jobs := #[]
  let mut tried := 0
  for (a,p) in seeds do
    if jobs.size ≥ limit || tried ≥ 8 then break
    if p.events.length == depth && a.motion.isSome then
      tried := tried+1
      jobs := jobs ++ RunPair.jobs m n c a p maxSteps (limit-jobs.size)
  if jobs.isEmpty then return
  modify fun r => {r with pairQueries := r.pairQueries+jobs.size, depth := max r.depth (depth+2)}
  let qs := jobs.map fun j => Query.mk "adjacent migration runs" j.trial.formula true
  let some answers ← solveBatch ask qs true | return
  for j in jobs, f in answers do
    if (← get).found.isSome || (← get).attempts ≥ remaining then return
    if !f.sat then continue
    let k := (Iteration.count.val f.values).toNat
    let h := (RunPair.second.val f.values).toNat
    if !j.checked f.values k h then continue
    let some word := RunPair.expandBoth (j.trial.word m f.values) j.a.slot k h | continue
    replay verify j.trial.owner word k h

private def explore (m n : Program) (c : Preimage.Change) (roots : Array Paths.Node)
    (remaining : Nat) (verify : Verify) (ask : Ask) (gap : Nat) : Explore Unit := do
  let mut ordinary : Array (Marked Paths.Node) := roots.map (none,·)
  let mut seeds := #[]
  let mut countedPaths := #[]
  let mut depth := 0
  let mut countedDepth := 1
  let reserve := maxNodes / 4
  -- A counted prefix consumes one slot. Only start its next level after
  -- the corresponding ordinary prefixes have supplied all their seeds.
  for _ in [:2*maxSteps] do
    let s ← get
    if s.stopped remaining then return
    let plain := s.queries - s.loopQueries
    let more := !ordinary.isEmpty && depth < maxSteps &&
      (seeds.isEmpty || plain < maxNodes-reserve)
    -- Keep inexpensive ordinary searches uninterrupted. After half the
    -- budget, interleave a ready counted level before the next plain one.
    let early := plain ≥ maxNodes / 2 && s.loopQueries < reserve && countedDepth ≤ depth
    if countedDepth < maxSteps && (!more || (early && !seeds.isEmpty)) then
      for (span,p) in seeds do
        if p.events.length == countedDepth then
          countedPaths := countedPaths.push (some span,p)
      let budget := if more then reserve-s.loopQueries else maxNodes-s.queries
      let jobs := level m n c countedPaths budget
      countedPaths ← advance m jobs (countedDepth+1) remaining verify ask true
      let left := budget - ((← get).queries-s.queries)
      adjacent m n c seeds countedDepth remaining left verify ask
      countedDepth := countedDepth+1
    else if more then
      for (_,p) in ordinary do
        if seeds.size ≥ maxNodes then break
        seeds := seeds ++ Accelerate.seeds m n c p maxSteps (maxNodes-seeds.size) (gap := gap)
      let budget := if seeds.isEmpty then maxNodes-s.queries else
        min (maxNodes-reserve-plain) (maxNodes-s.queries)
      let jobs := level m n c ordinary budget
      depth := depth+1
      ordinary ← advance m jobs depth remaining verify ask false
    else return

def search (m n : Program) (c : Preimage.Change) (roots : Array Paths.Node)
    (remaining : Nat) (verify : Verify) (ask : Ask := solveHistory) (gap := 0) : IO Search := do
  return (← (explore m n c roots remaining verify ask gap).run {}).2

end Fox.CLI.Counterexample
