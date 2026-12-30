import Fox.Equivalence.Locality
import Fox.Equivalence.Explore

/- A message relayed by a third participant can cross output blocks.
   Close over one case with all its participants, before the admission
   test. Capacity may reject a proposal but cannot change its contents. -/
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
  match localBatch m c e with
  | .error _ => none
  | .ok none => some (none,c)
  | .ok (some z) => some (some z,z.population[0]!)

def graph (a b : Flow.Model) : Graph Case Delivery where
  start := blank a
  valid _ := true
  moves _ := a.offers
  next c e := agree (call a c e) (call b c e)

def member (states : List Case) (c : Case) := decide (c ∈ states)

theorem locality {a b : Flow.Model} {states : List Case} (ctx : context a b)
    (ok : (graph a b).check states) : Composition.Local a b (member states) := by
  obtain ⟨start,closed⟩ := Graph.closed ok
  refine ⟨shared ctx,decide_eq_true start,?_⟩
  intro c e hc he
  obtain ⟨t,mem,step⟩ := (closed c (of_decide_eq_true hc)).2 e he
  obtain ⟨z,l,r⟩ := agreed (a := call a c e) (b := call b c e) step
  have read (m : Flow.Model) (h : call m c e = some (z,t)) :
      localBatch m c e = .ok z ∧ ∀ u, z = some u → u.population[0]! = t := by
    unfold call at h
    split at h <;> cases h
    · exact ⟨by assumption,by simp⟩
    · exact ⟨by assumption,by simp⟩
  obtain ⟨left,next⟩ := read a l
  refine ⟨left.trans (read b r).1.symm,?_⟩
  intro u hu
  rw [next u (Except.ok.inj (left.symm.trans hu))]
  exact decide_eq_true mem

-- A mismatch in this search could be masked by capacity. Leave it to
-- whole-population comparison or a replay with real public inputs.
def prove (a b : Flow.Model) : Option (Nat × Nat × {P : Case → Bool // Composition.Local a b P}) := do
  if ctx : context a b then
    guard (a.offers.length ≤ payloadLimit)
    let .checked states edges ok := explore (graph a b) | none
    return (states.length,edges,⟨member states,locality ctx ok⟩)
  none

end Fox.Equivalence.CaseClosure
