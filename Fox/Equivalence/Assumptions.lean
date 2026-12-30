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
  todo : Array (String × Slot × Record) := #[]
  states : Nat
  inputs : Nat := 0
  outputs : Nat := 0

private def Search.put (s : Search) (k : String) (x : Summary) :=
  {s with book := (k,x) :: s.book.filter (·.1 != k)}

-- Adding one argument checks exactly its new row or column, including
-- feedback to a role whose work introduced another input for itself.
private def Search.feed (s : Search) (e : Delivery) : Option Search := do
  let (k,i) := e
  let x := summary s.book k
  if i ∈ x.inputs then return s
  guard (s.inputs < payloadLimit && s.todo.size + x.states.length ≤ edgeLimit)
  let todo := x.states.foldl (fun q t => q.push (k,t,i)) s.todo
  return {s.put k {x with inputs := i :: x.inputs} with todo,inputs := s.inputs+1}

private def Search.save (s : Search) (k : String) (t : Slot) : Option Search := do
  let x := summary s.book k
  if t ∈ x.states then return s
  guard (concrete t && s.states < stateLimit && s.todo.size + x.inputs.length ≤ edgeLimit)
  let todo := x.inputs.foldl (fun q i => q.push (k,t,i)) s.todo
  return {s.put k {x with states := t :: x.states} with todo,states := s.states+1}

private def Search.send (s : Search) (a : Flow.Model) (k : String) (w : Record) : Option Search := do
  let x := summary s.book k
  if w ∈ x.outputs then return s
  guard (s.outputs < edgeLimit)
  let s := {s.put k {x with outputs := w :: x.outputs} with outputs := s.outputs+1}
  if let some e := Cascade.forward a.links k w then return ← s.feed e
  return s

private def discover (a : Flow.Model) : Option Book := do
  guard (a.roles.length ≤ stateLimit)
  let mut s : Search := {states := a.roles.length}
  for e in a.offers do s ← s.feed e
  for i in [:edgeLimit] do
    let some (k,x,e) := s.todo[i]? | break
    let r ← a.roles.lookup k
    let answer ← (x.turn r false e).toOption
    if let .commit t ws := answer then
      s ← s.save k t
      for w in ws do s ← s.send a k w
  return s.book

def prove (a b : Flow.Model) : Option {d : Book // check a b d} := do
  guard (context a b)
  let d ← discover a
  if h : check a b d then return ⟨d,h⟩
  none

end Fox.Equivalence.Composition
