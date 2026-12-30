import Fox.Equivalence.Closure

namespace Fox.Equivalence

def stateLimit := 512
def edgeLimit := 32768
def payloadLimit := 512

-- The limits bound the work of discovery. They do not appear in the
-- soundness theorems. A full table is only accepted after rechecking it.
inductive Outcome {S I : Type} [DecidableEq S] (g : Graph S I) where
  | checked (states : List S) (edges : Nat) (ok : g.check states = true)
  | mismatch (path : List I) (visited edges : Nat)
  | unresolved (why : String)

def explore {S I : Type} [DecidableEq S] (g : Graph S I) : Outcome g := Id.run do
  let mut todo := #[(g.start,([] : List I))]
  let mut states := [g.start]
  let mut edges := 0
  for i in [:stateLimit] do
    let some (s,path) := todo[i]? | break
    if !g.valid s then return .mismatch path.reverse todo.size edges
    for x in g.moves s do
      if edges ≥ edgeLimit then return .unresolved s!"Exceeded {edgeLimit} transitions."
      edges := edges+1
      let some t := g.next s x | return .mismatch (x :: path).reverse todo.size edges
      if t ∈ states then continue
      if todo.size ≥ stateLimit then return .unresolved s!"Exceeded {stateLimit} saved states."
      states := t :: states
      todo := todo.push (t,x :: path)
  if h : g.check states then return .checked states edges h
  return .unresolved "The proposed state set failed the closure check."

end Fox.Equivalence
