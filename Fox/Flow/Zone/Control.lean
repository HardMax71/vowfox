import Fox.Flow.Zone.Schedule
import Fox.Flow.Zone.Product

namespace Fox.Flow.Zone

structure Edge where
  index : Nat
  dest : Nat
  guard : Matrix
  retain : List Nat
  order : Array Nat := #[]
  deriving DecidableEq, Inhabited, Repr

structure Control where
  slots : Population
  active : Array Timers
  edges : List Edge
  deriving Inhabited, Repr

-- Use structural comparison for every part of a record, including the
-- history and live credits. The validator also checks the retrieved row
-- for exact equality, independently of the search order.
local instance {α β} [Ord α] [Ord β] : Ord (α × β) := Ord.lex inferInstance inferInstance
-- The derived recursive comparator is opaque to Lean's kernel. The
-- certificate has to compare payloads as well as tags during replay.
private def exprOrder : Expr → Expr → Ordering
  | .num x, .num y => compare x y
  | .var x, .var y => compare x y
  | .truth x, .truth y => compare x y
  | .choose a b c, .choose x y z => (exprOrder a x).then ((exprOrder b y).then (exprOrder c z))
  | .op a b c, .op x y z => (compare a x).then ((exprOrder b y).then (exprOrder c z))
  | x, y => compare x.ctorIdx y.ctorIdx

local instance : Ord Expr := ⟨exprOrder⟩
deriving instance Ord for Record, Slot

-- An empty order denotes the identity. Otherwise each destination
-- column records the source column from which it takes its clocks.
def source (o : Array Nat) (i : Nat) := o[i]?.getD i

@[simp] theorem source_empty : source #[] = id := by funext i; simp [source]

def reorder (o : Array Nat) (p : Population) :=
  if o.isEmpty then p else o.map fun i => p[i]!

abbrev Plan := Option (List Nat)

def arrange (pins : List Nat) (p : Population) : Array Nat := Id.run do
  let free := (List.range p.size).filter (!pins.contains ·)
  -- Stable insertion also reduces in the kernel.
  let sorted := free.foldr (fun i (xs : List Nat) =>
    let (before,after) := xs.span fun j => compare p[j]! p[i]! == .lt
    before ++ i :: after) []
  let mut order := Array.range p.size
  for i in free, j in sorted do order := order.set! i j
  return order

-- Validate the actual permutation, so correctness does not depend on
-- the comparison function, the sort or how ties are broken.
def orderFor (plan : Plan) (p : Population) : Array Nat :=
  match plan with
  | none => #[]
  | some pins =>
    let o := arrange pins p
    if o.toList.isPerm (List.range p.size) && pins.all (fun i => source o i == i)
      then o else #[]

def canonical (plan : Plan) (p : Population) := reorder (orderFor plan p) p

private abbrev Index := Std.TreeMap Population Nat

-- Small certificates reduce faster in the kernel with a linear scan.
private def buildIndex (cs : Array Control) : Option Index :=
  if cs.size ≤ 128 then none
  else some (cs.foldl (fun (t : Index) r => t.insert r.slots t.size) ∅)

private def lookup (cs : Array Control) (idx : Option Index) (p : Population) :=
  match idx with
  | none => cs.findIdx (fun (r : Control) => r.slots == p)
  | some t => t.getD p cs.size

def locate (cs : Array Control) := lookup cs (buildIndex cs)

def knownAt (cs : Array Control) (find : Population → Nat) (p : Population) :=
  decide ((cs[find p]?).map Control.slots = some p)

def known (cs : Array Control) := knownAt cs (locate cs)

def entries (m : Model) (c : Case) : List (Delivery × Matrix) :=
  let ds := timers m c
  let ordinary := (Flow.inputs m c (fun _ => true)).map fun e => (e, ready ds)
  let forced := ds.map fun (i,d) => ((c[i-1]!.1, Record.mk "after" []), expiry ds i d)
  ordinary ++ forced

-- Each internal delivery to a still-running clock must arrive on time.
def deadlinesGuard (m : Model) (c : Case) (b : Batch) : Matrix :=
  (watched m c b.watch).map fun (j,d) => ⟨j+1,0,d⟩

structure Move where
  index : Nat
  target : Population
  guard : Matrix
  retain : List Nat

def move (m : Model) (p : Population) (i : Nat) (g : Matrix) (b : Batch) : Move :=
  let next := b.population[0]!
  ⟨i,p.set! i (strip next),g ++ deadlinesGuard m p[i]! b,retained m p[i]! next b.reset⟩

def moves (m : Model) (p : Population) : List Move :=
  (List.range p.size).flatMap fun i =>
    (entries m p[i]!).filterMap fun (e,g) =>
      match decision m p i e with
      | .ok (some b) => some (move m p i g b)
      | _ => none

def edgeAt (find : Population → Nat) (plan : Plan) (t : Move) : Edge :=
  ⟨t.index,find (canonical plan t.target),t.guard,t.retain,orderFor plan t.target⟩

def edge (cs : Array Control) (plan : Plan) := edgeAt (locate cs) plan

def eligible (m : Model) (p : Population) (i : Nat) :=
  ordinaryMayCommit m p[i]! || (Flow.inputs m p[i]! (fun _ => true)).all fun e =>
    match decision m p i e with | .ok none => true | _ => false

-- Reconstruct every row from its source records. A missing destination
-- or a spurious edge invalidates the table. Faults are checked separately
-- because the untimed control graph can include unreachable rows.
def checkRow (m : Model) (cs : Array Control) (find : Population → Nat) (plan : Plan) (r : Control) :=
  let p := r.slots
  let next := moves m p
  decide (r.active = p.map (timers m)) &&
    (List.range p.size).all (eligible m p) &&
    next.all (fun t => knownAt cs find (canonical plan t.target)) &&
    decide (r.edges = (next.map (edgeAt find plan)).eraseDups)

def validRow (m : Model) (cs : Array Control) := checkRow m cs (locate cs)

-- Keep the index outside the lookup closure in the compiled validator.
@[noinline] private def audit (m : Model) (cs : Array Control) (count : Nat) (plan : Plan) (idx : Option Index) :=
  let find := lookup cs idx
  dense m && knownAt cs find (flat (initial m count)) && cs.all (checkRow m cs find plan)

def valid (m : Model) (cs : Array Control) (count := 1) (plan : Plan := none) :=
  audit m cs count plan (buildIndex cs)

theorem valid_parts {m cs n plan} (h : valid m cs n plan) :
    dense m ∧ known cs (flat (initial m n)) ∧ ∀ j (hj : j < cs.size), validRow m cs plan cs[j] := by
  simp only [valid,audit,Bool.and_eq_true,Array.all_eq_true,and_assoc] at h
  exact h

private def decisionLimit := 100000

-- Identical records in one row make the same untimed decision, even
-- when the clock ages differ. Cache only the local result. Each position
-- still gets its own guard, resets and destination order. checkRow
-- independently recomputes moves at every position without this cache.
private def expand (m : Model) (p : Population) (attempts seen : Nat) :
    SearchResult (Nat × Array Move) := do
  let mut count := attempts
  let mut cache : List (Case × List (Matrix × Batch)) := []
  let mut out := #[]
  for c in p, i in [:p.size] do
    let mut hits := []
    if let some prev := cache.lookup c then
      hits := prev
    else
      payloadLimits m c false
      let events := entries m c
      count := count + events.length
      if count > decisionLimit then
        throw <| SearchError.exhausted s!"clock zone decision budget, {count} decisions (limit {decisionLimit}), {seen} control states"
          {resource := .decisions, count, limit := decisionLimit}
      hits := events.filterMap fun (e,g) =>
        match decision m p i e with
        | .ok (some b) => some (g,b)
        | _ => none
      cache := (c,hits) :: cache
    if (out.size + hits.length) * p.size > candidateSlots then
      throw <| SearchError.exhausted s!"clock zone candidate populations exceed {candidateSlots} slots"
        {resource := .candidateSlots, count := (out.size + hits.length) * p.size, limit := candidateSlots}
    for (g,b) in hits do out := out.push (move m p i g b)
  return (count,out)

def searchControls (m : Model) (count : Nat) (plan : Plan) : SearchResult (Array Control) := do
  unless dense m do throw {message := "inconclusive: clock zones require overlapping timers"}
  if count == 0 then throw {message := "empty population"}
  populationBudget m count
  let mut seen := #[flat (initial m count)]
  let mut index : Index := (∅ : Index).insert seen[0]! 0
  let mut all := #[]
  let mut attempts := 0
  -- One decision may yield several indexed destinations. Bound the
  -- queue separately and check closure before accepting a table.
  for _ in [:decisionLimit+2] do
    if all.size == seen.size then
      unless valid m all count plan do throw {message := "inconclusive: incomplete clock transitions"}
      return all
    let p := seen[all.size]!
    let (used,next) ← expand m p attempts seen.size
    attempts := used
    let mut edges := []
    for t in next do
      let o := orderFor plan t.target
      let dest := reorder o t.target
      let j := index.getD dest seen.size
      if j == seen.size then
        if seen.size > decisionLimit then
          throw <| SearchError.exhausted s!"clock zone table budget, {seen.size} new states (limit {decisionLimit})"
            {resource := .controlStates, count := seen.size, limit := decisionLimit}
        if seen.size * count > candidateSlots then
          throw <| SearchError.exhausted s!"clock zone table budget, {seen.size * count} new slots (limit {candidateSlots})"
            {resource := .controlSlots, count := seen.size * count, limit := candidateSlots}
        index := index.insert dest j
        seen := seen.push dest
      edges := Edge.mk t.index j t.guard t.retain o :: edges
    all := all.push ⟨p,p.map (timers m),edges.reverse.eraseDups⟩
  throw {message := s!"inconclusive: clock zone decision budget (limit {decisionLimit})"}

def controls (m : Model) (count := 1) (plan : Plan := none) : Check (Array Control) :=
  (searchControls m count plan).mapError (·.message)

-- At zero delay the first overdue case owns the scheduler. Otherwise
-- every case must be ready before a single case can advance.
def clear (ds : Array Timers) (k : Nat) : Box :=
  (List.range k).map fun i => (i,ready ds[i]!)

def access (n : Nat) (ds : Array Timers) (i : Nat) : World :=
  -- No other case can lock the scheduler. Splitting on whether our own
  -- timer is overdue would keep two pieces for the same set of ages.
  if (List.range ds.size).all (fun j => j == i || ds[j]!.isEmpty) then [[]] else
    clear ds ds.size :: World.subtract n (clear ds i) [(i,ready ds[i]!)]

def permits (n : Nat) (ds : Array Timers) (i : Nat) (guard : Matrix) (f : Nat → Nat)
    (target : Box) : World :=
  let ts := ds[i]!
  World.meet n (before n (ready ts) (limits ts) i guard f target) (access n ds i)

theorem permits_iff (n : Nat) (ds : Array Timers) (i : Nat) (g : Matrix) (f : Nat → Nat)
    (target : Box) (v : Clocks) :
    Member (permits n ds i g f target) v ↔ Member (access n ds i) v ∧
      ∃ d, (d = 0 ∨ Sat (ready ds[i]!) (v i) ∧
          ∃ b ∈ limits ds[i]!, b.holds (advance (v i) d)) ∧
        Sat g (advance (v i) d) ∧ Holds target (replaceAt v i (advance (v i) d ∘ f)) := by
  rw [permits,World.meet_iff,and_comm,before_iff]

structure Fault where
  index : Nat
  guard : Matrix
  reason : String

def failures (m : Model) (p : Population) (i : Nat) (e : Delivery) (g : Matrix) : List Fault :=
  match decision m p i e with
  | .error msg => [⟨i,g,s!"{msg} at [{i+1}] {e.1}.{e.2.tag}"⟩]
  | .ok none => []
  | .ok (some b) =>
    (deadlinesGuard m p[i]! b).map fun h =>
      ⟨i,h.flip :: g,s!"delivery to overdue participant {p[i]![h.i-1]!.1} at [{i+1}] {e.1}.{e.2.tag}"⟩

def faults (m : Model) (p : Population) : List Fault :=
  (List.range p.size).flatMap fun i =>
    (entries m p[i]!).flatMap fun (e,g) => failures m p i e g

end Fox.Flow.Zone
