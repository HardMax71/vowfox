import Fox.Migration.Paths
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

def Search.summary (s : Search) := Json.mkObj [
  ("method",toJson "symbolic paths"), ("queries",toJson s.queries),
  ("maxQueries",toJson maxNodes), ("depthTried",toJson s.depth),
  ("maxSteps",toJson maxSteps), ("solverFailed",toJson s.failed)]

-- Divide a level's allowance between live prefixes so one broad port
-- cannot take the entire budget before a second case gets a turn.
private def level (m n : Program) (c : Preimage.Change) (ps : Array Paths.Node)
    (budget : Nat) : Array Paths.Trial := Id.run do
  let mut out := #[]
  for p in ps, i in [:ps.size] do
    if out.size ≥ budget then break
    let share := max 1 ((budget - out.size) / (ps.size - i))
    out := out ++ Paths.expand m n c p share
  return out

def search (m n : Program) (c : Preimage.Change) (roots : Array Paths.Node)
    (remaining : Nat) (verify : String → Distinguish.Word → Option Json)
    (ask : Ask := solveHistory) : IO Search := do
  let mut frontier := roots
  let mut log : Search := {}
  for depth in [:maxSteps] do
    if frontier.isEmpty || log.queries ≥ maxNodes || log.attempts ≥ remaining then break
    let jobs := level m n c frontier (maxNodes - log.queries)
    if jobs.isEmpty then break
    log := {log with queries := log.queries + jobs.size, depth := depth+1}
    let queries := jobs.map fun t => Query.mk "migration path" t.formula true
    let answers ← try ask queries catch _ => return {log with failed := true}
    if answers.size != jobs.size then return {log with failed := true}
    frontier := #[]
    for t in jobs, f in answers do
      if !f.sat then continue
      if !t.formula.holds f.values then return {log with failed := true}
      if let some next := t.next then
        if depth+1 < maxSteps then frontier := frontier.push next
      else
        if log.attempts ≥ remaining then return log
        log := {log with attempts := log.attempts+1}
        let some proof := verify t.owner (t.word m f.values) | continue
        return {log with found := some (t.owner,proof)}
  return log

end Fox.CLI.Counterexample
