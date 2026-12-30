import Fox.Equivalence.Alphabet
import Fox.Equivalence.Explore

/- Cross-check the rejecting cases of the checker itself. No search
   result, including one produced by explore, may bypass these checks. -/
namespace EquivalenceTests
open Fox.Equivalence

def loop : Graph Nat Unit where
  start := 0
  valid _ := true
  moves _ := [()]
  next s _ := some (1-s)

example : loop.check [0,1] = true := by decide
example : loop.check [0] = false := by decide
example : loop.check [1] = false := by decide
example : ({loop with valid := fun n => n != 1}).check [0,1] = false := by decide
example : ({loop with next := fun _ _ => none}).check [0,1] = false := by decide
example : agree (none : Option (Nat × Nat)) none = none := by decide
example : agree (some (0,1)) (some (1,1)) = none := by decide
example : agree (some (1,0)) (some (1,1)) = none := by decide

private def exhausted (g : Graph Nat Unit) :=
  match explore g with
  | .unresolved _ => true
  | _ => false

#guard exhausted {loop with next := fun n _ => some (n+1)}
#guard exhausted {loop with moves := fun _ => List.replicate (edgeLimit+1) ()}

#check Ordinary.sound
#check Linked.sound
#check tuples_iff
#check Linked.moves_iff
end EquivalenceTests
