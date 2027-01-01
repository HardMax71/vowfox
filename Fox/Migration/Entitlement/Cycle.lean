import Fox.Migration.Entitlement.Potential
import Fox.Migration.Entitlement.Loss

/- This search only suggests histories to refute a floor. A path through
   the universal graph could turn back time or restart a spent deadline.
   Search from the actual saved age and close a cycle only on the same
   frame, stack AND age. Loss.check and wire replay decide what to report. -/
namespace Fox.Migration.Entitlement.Cycle
open Fox.Equivalence Ordinary

-- Bound expansion separately from discovery of distinct frames.
def callLimit := 4096

variable {es : List Event}

private structure Edge (es : List Event) where
  bound : Flow.Zone.Bound
  input : Loss.Input es
  low : Int

private structure Vertex where
  saved : Overdue.Saved
  back : List Flow.Zone.Bound

-- Try an immediate arrival and, if still available, the first overdue
-- millisecond. Every edge records a delay from its own source vertex.
private def successor (rules : Rules) (port : String) (a b : Ordinary.Model)
    (s : Overdue.Saved) (x : Loss.Input es) : Option (Overdue.Saved × Int × Int) := do
  let ((l,_,_),t) ← Overdue.step a es s x
  let ((r,_,_),u) ← Overdue.step b es s x
  guard (t = u ∧ a.delay t.1.current = b.delay u.1.current)
  let _ ← next rules (some (l,t.1)) (some (r,u.1))
  return (t,Potential.changes (forPort port (entries rules l.1 r.1)))

-- A bound p(t) - p(s) ≤ w has source j and target i. Keep the actual
-- input even for parallel edges with the same endpoints and weight.
private def discover (rules : Rules) (port : String) (a b : Ordinary.Model)
    (es : List Event) (root : Overdue.Saved) :
    Option (Array Vertex × Array (List (Edge es))) := do
  let mut vertices : Array Vertex := #[⟨root,[]⟩]
  let mut edges := #[]
  let mut tried := 0
  for i in [:stateLimit] do
    let some v := vertices[i]? | break
    let s := v.saved
    guard (a.delay s.1.current = b.delay s.1.current)
    let later := (a.delay s.1.current).toList.filterMap fun d =>
      if s.2 ≤ d then some (d+1-s.2) else none
    let mut outgoing := #[]
    for wait in 0 :: later do
      for event in es.attach do
        guard (tried < edgeLimit)
        tried := tried+1
        let input := (wait,event)
        let some (t,net,low) := successor rules port a b s input | continue
        let j := (vertices.findIdx? (fun w => decide (w.saved = t))).getD vertices.size
        if i == j && low == 0 then continue
        let edge : Edge es := ⟨⟨j,i,net⟩,input,low⟩
        if j == vertices.size then
          guard (j < stateLimit)
          vertices := vertices.push ⟨t,edge.bound :: v.back⟩
        outgoing := outgoing.push edge
    -- At equal depth prefer a complete repeat to its expiry alone.
    -- Both can expose the same loss inside the last turn.
    let (repeatable,other) := outgoing.toList.partition (·.bound.i == i)
    edges := edges.push (repeatable ++ other)
  return (vertices,edges)

-- Stop on the first *turn* containing a loss. Its first failing credit
-- may occur before the last request or even before the last answer.
private def expand (entry loop : List (Edge es)) : Option (List (Loss.Input es)) := do
  let mut path := []
  let mut todo := entry
  let mut surplus := 0
  for _ in [:callLimit] do
    let e :: rest := if todo.isEmpty then loop else todo | none
    path := e.input :: path
    if surplus + e.low < 0 then return path.reverse
    surplus := surplus + e.bound.k
    todo := rest
  none

private def repeatCycle (vertices : Array Vertex) (edges : Array (List (Edge es))) :
    Option (List (Loss.Input es)) := do
  -- Placement takes the highest index, including coordinate zero.
  let z := edges.toList.flatMap fun out => out.map Edge.bound
  let cycle ← Placement.negativeCycle? (vertices.size-1) z
  let head ← cycle.head?
  let start ← vertices[head.j]?
  -- Parallel moves reach exactly the same frame and age. Choose the
  -- least net gain on each hop, so a slow debit cannot hide a faster
  -- one behind the replay limit. Recheck every credit on the new word.
  let choose (k : Flow.Zone.Bound) := do
    let out ← edges[k.j]?
    (out.filter (·.bound.i == k.i)).minOn? (·.bound.k)
  expand (← start.back.reverse.mapM choose) (← cycle.mapM choose)

-- At each call depth, a smaller surplus at the same timed vertex
-- exposes every later loss reachable from a larger one. Only the next
-- layer is replaced. A cheaper *longer* route cannot cancel an earlier
-- one before it gets its turn. All paths are stored in reverse.
private structure Arrival (es : List Event) where
  surplus : Int
  path : List (Loss.Input es)

structure Plan (es : List Event) where
  word : List (Loss.Input es)
  visits : Nat
  fallback : Bool

-- Bound repeated scans independently of graph construction. Dense
-- frontiers can still use the single negative cycle search on exhaustion.
def visitLimit := 8 * edgeLimit

private def schedule (vertices : Array Vertex) (edges : Array (List (Edge es)))
    (budget : Nat) : Option (Plan es) := do
  let mut best : Array (Option Int) := (Array.replicate vertices.size none).setIfInBounds 0 (some 0)
  let mut frontier : Array (Option (Arrival es)) :=
    (Array.replicate vertices.size none).setIfInBounds 0 (some ⟨0,[]⟩)
  let mut visits := 0
  for _ in [:callLimit] do
    let mut pending : Array (Option (Arrival es)) := Array.replicate vertices.size none
    let mut changed := false
    for here in frontier, out in edges do
      let some a := here | continue
      for e in out do
        if visits ≥ budget then
          let path ← repeatCycle vertices edges
          return ⟨path,visits,true⟩
        visits := visits+1
        if a.surplus + e.low < 0 then return ⟨(e.input :: a.path).reverse,visits,false⟩
        let j := e.bound.i
        let net := a.surplus + e.bound.k
        let prior ← best[j]?
        if prior.any (· ≤ net) then continue
        best := best.setIfInBounds j (some net)
        pending := pending.setIfInBounds j (some ⟨net,e.input :: a.path⟩)
        changed := true
    if !changed then break
    frontier := pending
  none

def plan (rules : Rules) (a b : Ordinary.Model) (es : List Event) (root : Overdue.Saved)
    (budget := visitLimit) : Option (Plan es) := do
  let p ← floorPort rules
  let (vertices,edges) ← discover rules p a b es root
  schedule vertices edges (min budget visitLimit)

def propose (rules : Rules) (a b : Ordinary.Model) (es : List Event) (root : Overdue.Saved) :
    Option (List (Loss.Input es)) :=
  (plan rules a b es root).map Plan.word

end Fox.Migration.Entitlement.Cycle
