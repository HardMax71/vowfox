import Fox.Equivalence.Locality
import Fox.Equivalence.Explore

/- A message relayed by a third participant can cross output blocks.
   Close over one case with all its participants after checking
   whether its own load could ever fit. Admission still checks all cases. -/
namespace Fox.Equivalence.CaseClosure
open Flow Composition

local instance : BEq Slot := instBEqOfDecidableEq
local instance : DecidableEq Batch := by
  intro x y
  cases x
  cases y
  simp only [Batch.mk.injEq]
  infer_instance

private def call (m : Flow.Model) (c : Case) (e : Delivery) : Option (Option Batch × Case) :=
  match candidate m c e with
  | .error _ => none
  | .ok none => some (none,c)
  | .ok (some z) => some (some z,z.population[0]!)

def graph (a b : Flow.Model) : Graph Case Delivery where
  start := blank a
  valid _ := true
  moves _ := a.offers
  next c e := agree (call a c e) (call b c e)

def member (states : List Case) (c : Case) := decide (c ∈ states)

theorem stable {a b : Flow.Model} {states : List Case} {root} (ctx : context a b)
    (ok : ((graph a b).rooted root).check states) : Composition.Stable a b (member states) := by
  obtain ⟨_,closed⟩ := Graph.closed ok
  refine ⟨shared ctx,?_⟩
  intro c e hc he
  obtain ⟨t,mem,step⟩ := (closed c (of_decide_eq_true hc)).2 e he
  obtain ⟨z,l,r⟩ := agreed (a := call a c e) (b := call b c e) step
  have read (m : Flow.Model) (h : call m c e = some (z,t)) :
      candidate m c e = .ok z ∧ ∀ u, z = some u → u.population[0]! = t := by
    unfold call at h
    split at h <;> cases h
    · exact ⟨by assumption,by simp⟩
    · exact ⟨by assumption,by simp⟩
  obtain ⟨left,next⟩ := read a l
  refine ⟨left.trans (read b r).1.symm,?_⟩
  intro u hu
  rw [next u (Except.ok.inj (left.symm.trans hu))]
  exact decide_eq_true mem

theorem locality {a b : Flow.Model} {states : List Case} (ctx : context a b)
    (ok : (graph a b).check states) : Composition.Local a b (member states) :=
  ⟨stable (root := blank a) ctx ok,decide_eq_true (Graph.closed ok).1⟩

-- Start with each saved case, sharing equal states and a single search
-- budget. The global admission check still sees the whole population.
def live (a b : Flow.Model) (pop : Population) :
    Option (Nat × Nat × {P : Case → Bool // Composition.Stable a b P}) := do
  if ctx : context a b then
    guard (a.offers.length ≤ payloadLimit)
    let root :: rest := pop.toList | none
    let (edges,states) ← exploreTogether ((graph a b).rooted root) rest
    return (states.val.length,edges,⟨member states.val,stable ctx states.property⟩)
  none

-- A mismatch could still be masked by other holders. Leave it to
-- whole-population comparison or a replay with real public inputs.
def prove (a b : Flow.Model) : Option (Nat × Nat × {P : Case → Bool // Composition.Local a b P}) := do
  if ctx : context a b then
    guard (a.offers.length ≤ payloadLimit)
    let .checked states edges ok := explore (graph a b) | none
    return (states.length,edges,⟨member states,locality ctx ok⟩)
  none

end Fox.Equivalence.CaseClosure
