import Fox.Migration.Entitlement
import Fox.Equivalence.Explore
import Fox.Application.Placement

/- The search proposes one lower bound per business frame. Only check
   can justify a release. It runs both machines again, including all
   intermediate payments, independently of the proposed inequalities. -/
namespace Fox.Migration.Entitlement.Potential
open Fox.Equivalence Ordinary

def labelled (port : String) (bounds : Bounds) : List Tracked :=
  bounds.map fun (s,n) => (s,store [] port ⟨0,0,n⟩)

def check (rules : Rules) (a b : Ordinary.Model) (es : List Event)
    (root : State) (bounds : Bounds) : Bool :=
  match floorPort rules with
  | none => false
  | some p => ((Entitlement.graph rules a b es (.potential bounds)).rooted (root,[])).check
      (labelled p bounds)

variable {rules : Rules} {a b : Ordinary.Model} {es : List Event} {root : State} {bounds : Bounds}

theorem checked (ok : check rules a b es root bounds) :
    ∃ states, ((Entitlement.graph rules a b es (.potential bounds)).rooted (root,[])).check states := by
  unfold check at ok
  split at ok
  · contradiction
  · exact ⟨_,ok⟩

-- Compare the two projections separately. In particular a missing
-- request in the middle cannot disappear through zipping the traces.
theorem sound (ok : check rules a b es root bounds)
    (xs : List (Nat × {e // e ∈ es})) :
    ∃ l r t, run (onEvents a es) root xs = some (l,t) ∧
      run (onEvents b es) root xs = some (r,t) ∧ Honours rules l r ∧
      a.delay t.current = b.delay t.current := by
  obtain ⟨_,closed⟩ := checked ok
  exact soundFrom closed xs

-- For discovery only, forget credit but retain the paired public turns.
private def frames (rules : Rules) (a b : Ordinary.Model) (es : List Event) (root : State) :
    Graph State (Nat × Event) :=
  {Ordinary.graph a b es with
    start := root
    next := fun s x => next rules (call a s x) (call b s x)}

-- Summarise a batch by its total change and its lowest prefix including
-- zero. A loss followed by a gain still imposes an entry requirement.
def changes (xs : List Amount) : Int × Int :=
  xs.foldl (fun (net,low) e =>
    let value := net + (e.2 - e.1)
    (value,min value low)) (0,0)

private def constraints (rules : Rules) (port : String) (a b : Ordinary.Model)
    (g : Graph State (Nat × Event)) (states : List State) : Option Flow.Zone.Matrix := do
  -- Coordinate zero is the constant zero. All frame indices start at one.
  let start ← states.findIdx? (fun s => decide (s = g.start))
  let mut edges := #[Flow.Zone.Bound.mk (start+1) 0 0]
  for s in states, i in [:states.length] do
    let mut low : Int := 0
    for x in g.moves s do
      let some (l,t) := call a s x | none
      let some (r,_) := call b s x | none
      let j ← states.findIdx? (fun u => decide (t = u))
      let (change,minimum) := changes (forPort port (entries rules l.1 r.1))
      low := min low minimum
      -- p(t) - p(s) ≤ net, even when no credit was issued.
      if i != j || change < 0 then edges := edges.push ⟨j+1,i+1,change⟩
    if low < 0 then edges := edges.push ⟨0,i+1,low⟩
  return edges.toList

def propose (rules : Rules) (a b : Ordinary.Model) (es : List Event) (root : State) :
    Option (Bounds × Nat) := do
  let port ← floorPort rules
  let g := frames rules a b es root
  let .checked states edges _ := explore g | none
  let z ← constraints rules port a b g states
  let .point credit _ _ := Placement.solve states.length z | none
  return (states.mapIdx (fun i s => (s,credit (i+1))),edges)

end Fox.Migration.Entitlement.Potential
