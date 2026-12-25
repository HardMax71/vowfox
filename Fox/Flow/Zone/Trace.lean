import Fox.Flow.Zone.Orbit

/- Counterexamples are diagnostics. Search only after a negative result.
   Keep the host population in its original order, even when the solver
   sorts anonymous slots. Check each concrete attempt with host dispatch. -/
namespace Fox.Flow.Zone.Trace

structure Step where
  slot : Nat
  delay : Nat
  input : Delivery
  target : Population
  deriving Inhabited

structure Path where
  steps : Array Step := #[]
  last : Population
  note : String := ""

abbrev Labels := String → Record → String

def labels (m : Model) (doc : Node) : Labels :=
  let keys : List (Int × String) := doc.fold fun t _ children =>
    if children.isEmpty && t.startsWith "\"" then [(keyValue t,t)] else children.flatten
  fun role r => Id.run do
    let some worker := m.roles.lookup role | return concreteRecord r
    let p := worker.program
    let fields := ((p.states ++ p.events).lookup r.tag).getD []
    let format : Display := { field := fun _ name n =>
      match (fields.lookup name).bind (p.types.lookup ·) with
      | some .key => (keys.lookup n).getD s!"key({n})"
      | _ => toString n }
    return format.record r

def describe (showRecord : Labels) (i dt : Nat) (e : Delivery) :=
  s!"[{i+1}] +{dt} ms {e.1}.{showRecord e.1 e.2}"

def Path.lines (p : Path) (showRecord : Labels) : List String :=
  let steps := p.steps.toList.zipIdx.map fun (x,j) =>
    s!"step {j+1}: {describe showRecord x.slot x.delay x.input}"
  (if steps.isEmpty then ["start: fresh"] else steps) ++
    (if p.note.isEmpty then [] else [p.note])

-- Only bounds 0 - x ≤ k impose a lower bound on elapsed time. Two
-- running clocks advance together. Pull the destination back through
-- the resets and column permutation before choosing the earliest delay.
private def choices (s : System) (p : Population) (x : Sets) : List (Nat × Nat) := Id.run do
  let some r := s.cs[s.index p]? | return []
  let mut out := #[]
  for e in r.edges do
    for z in x[e.dest]?.getD [] do
      let g := (realign e.order z).foldl (fun acc (i,bs) =>
        if i != e.index then acc else
        pull (fun j => if e.retain.contains j then j else 0) bs ++ acc) e.guard
      out := out.push (e.index,firstDelay (age p[e.index]!) g)
      if out.size >= 4096 then return out.toList
  return out.toList

structure Search (α : Type) where
  model : Model
  count : Nat
  solver : Solver α
  stuck : α
  contains : α → Population → Bool
  candidates : Population → α → List (Nat × Nat)

def joint (s : System) (plan : Plan) : Search Sets where
  model := s.model
  count := s.count
  solver := s.solver
  stuck := s.stuck
  contains x p := s.contains x (reorder (orderFor plan (flat p)) p)
  candidates p x :=
    let o := orderFor plan (flat p)
    (choices s (reorder o p) x).map fun (i,d) => (source o i,d)

def separate (s : System) (k : Nat) : Search (Independent.Family k) where
  model := s.model
  count := k
  solver := Independent.solver s k
  stuck := Independent.stuck s k
  contains := Independent.contains s
  candidates p xs := Id.run do
    let mut out := #[]
    for r in xs, _ in [:256] do
      for i in List.finRange k do
        for (_,d) in choices s #[p[i.val]!] (r i) do
          out := out.push (i.val,d)
          if out.size >= 4096 then return out.toList
    return out.toList

variable {α : Type}

private def choose (t : Search α) (p : Population) (goal : α) : Option Step := do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut budget := 4096
  for (i,d) in t.candidates p goal do
    if seen.contains (i,d) then continue
    seen := seen.insert (i,d)
    for a in Host.availableAt t.model p i d do
      guard (budget > 0)
      budget := budget - 1
      let .ok (some b) := Host.dispatch t.model p a | continue
      if t.contains goal b.population then return ⟨i,d,a.input,b.population⟩
  none

-- Backward layers give a decreasing distance to the target. Stuttering
-- cannot shorten a path, so every reconstructed step must be a commit.
def reach (t : Search α) (goal : α) (via : Option α := none) : Option Path := do
  let mut p := initial t.model t.count
  let mut layer := goal
  let mut layers := []
  for depth in [:65] do
    if t.contains layer p then
      let mut steps := #[]
      for dest in layers do
        let hit ← choose t p dest
        steps := steps.push hit
        p := hit.target
      guard (t.contains goal p)
      return ⟨steps,p,""⟩
    guard (depth < 64)
    layers := layer :: layers
    let prev := t.solver.step false layer
    layer := t.solver.join layer (if let some a := via then t.solver.meet a prev else prev)
    guard (t.solver.fits layer)
  none

private def avoid (t : Search α) (region : α) (untilGuard : Option α := none) : Option Path := do
  let mut p := initial t.model t.count
  guard (t.contains region p)
  let mut visited := #[p]
  let mut steps := #[]
  for depth in [:65] do
    if let some g := untilGuard then
      unless t.contains g p do
        return ⟨steps,p,"the required condition fails before the goal is reached"⟩
    if t.contains t.stuck p then
      let reason := if t.contains (t.solver.atom .deadlock) p then "deadlock" else "finished"
      return ⟨steps,p,reason ++ ": no further batch can commit"⟩
    guard (depth < 64)
    let hit ← choose t p region
    steps := steps.push hit
    p := hit.target
    if let some i := visited.findIdx? (· == p) then
      return ⟨steps,p,s!"loop: repeat from step {i+1}"⟩
    visited := visited.push p
  none

private def nextStep (t : Search α) (goal : α) : Option Path := do
  let p := initial t.model t.count
  if t.contains t.stuck p && t.contains goal p then
    return ⟨#[],p,"no batch can commit, so the state stays unchanged"⟩
  let hit ← choose t p goal
  return ⟨#[hit],hit.target,""⟩

def counterexample (t : Search α) (a : Assertion) : Option Path := do
  let eval := t.solver.eval 64
  match a with
  | .always true q => reach t (t.solver.neg (← eval q))
  | .neg (.eventually false q) => reach t (← eval q)
  | .neg (.untilOp false p q) => reach t (← eval q) (some (← eval p))
  | .eventually true _ | .neg (.always false _) => avoid t (t.solver.neg (← eval a))
  | .untilOp true p _ => avoid t (t.solver.neg (← eval a)) (some (← eval p))
  | .next true q => nextStep t (t.solver.neg (← eval q))
  | .neg (.next false q) => nextStep t (← eval q)
  | _ => none

def fault (s : System) (plan : Plan) (showRecord : Labels) : Option (String × Path) := do
  guard (s.count <= 64 && s.cs.size <= 4096)
  let path ← reach (joint s plan) s.errors
  let p := path.last
  for f in faults s.model (flat p) do
    let d := firstDelay (age p[f.index]!) f.guard
    for a in Host.availableAt s.model p f.index d do
      if let .error why := Host.dispatch s.model p a then
        let reason := s!"{why} at [{f.index+1}] {a.input.1}.{a.input.2.tag}"
        return (reason, { path with note := s!"blocked: {describe showRecord f.index d a.input}" })
  none

end Fox.Flow.Zone.Trace
