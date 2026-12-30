import Fox.Equivalence.Composition
import Fox.Equivalence.Explore

/- Infer finite caller assumptions without exploring products of local
   states. Discovery can fail or overestimate what the parent can reach.
   Only the independent composition check can establish substitution. -/
namespace Fox.Equivalence.Composition
open Flow

local instance : BEq Slot := instBEqOfDecidableEq
local instance : BEq Record := instBEqOfDecidableEq

private structure Search where
  book : Book := []
  todo : Array (String × Slot × Block) := #[]
  states : Nat
  cost : Nat := 0
  inputs : Nat := 0
  outputs : Nat := 0

private def Search.put (s : Search) (k : String) (x : Summary) :=
  {s with book := (k,x) :: s.book.filter (·.1 != k)}

-- Adding one argument checks exactly its new row or column, including
-- feedback to a role whose work introduced another input for itself.
private def Search.feed (s : Search) (k : String) (i : Block) : Option Search := do
  let x := summary s.book k
  if i.isEmpty || i ∈ x.inputs then return s
  let inputs := s.inputs + i.length
  let cost := s.cost + x.states.length * i.length
  guard (inputs ≤ payloadLimit && cost ≤ edgeLimit)
  let todo := x.states.foldl (fun q t => q.push (k,t,i)) s.todo
  return {s.put k {x with inputs := i :: x.inputs} with todo,inputs,cost}

private def Search.save (s : Search) (k : String) (t : Slot) : Option Search := do
  let x := summary s.book k
  if t ∈ x.states then return s
  let cost := s.cost + (x.inputs.map List.length).sum
  guard (concrete t && s.states < stateLimit && cost ≤ edgeLimit)
  let todo := x.inputs.foldl (fun q i => q.push (k,t,i)) s.todo
  return {s.put k {x with states := t :: x.states} with todo,cost,states := s.states+1}

-- One output block is one decision's work. Routing can interleave
-- destinations and leave some work external. Keep repetitions in order.
private def Search.send (s : Search) (a : Flow.Model) (k : String) (ws : Block) : Option Search := do
  let x := summary s.book k
  if ws ∈ x.outputs then return s
  let outputs := s.outputs + ws.length
  guard (outputs ≤ edgeLimit)
  let mut next := {s.put k {x with outputs := ws :: x.outputs} with outputs}
  let q := forward a.links k ws
  for j in (q.map Prod.fst).eraseDups do
    next ← next.feed j (project j q)
  return next

private def Search.read (s : Search) (a : Flow.Model) (k : String) (x : Slot) (es : Block) :
    Option Search := do
  let r ← a.roles.lookup k
  let mut next := s
  let mut slot := x
  for e in es do
    let answer ← (slot.turn r false e).toOption
    let .commit t ws := answer | return next
    next ← next.send a k ws
    slot := t
  next.save k slot

private def discover (a : Flow.Model) : Option Book := do
  guard (a.roles.length ≤ stateLimit)
  let mut s : Search := {states := a.roles.length}
  for (k,e) in a.offers do s ← s.feed k [e]
  for i in [:edgeLimit] do
    let some (k,x,es) := s.todo[i]? | break
    s ← s.read a k x es
  return s.book

def prove (a b : Flow.Model) : Option {d : Book // check a b d} := do
  guard (context a b)
  let d ← discover a
  if h : check a b d then return ⟨d,h⟩
  none

end Fox.Equivalence.Composition
