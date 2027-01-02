import TestSupport.Proof
import Fox.Equivalence.Components
import Fox.Equivalence.Admission
import Fox.Equivalence.CaseClosure
import Fox.Flow.Evidence

open Fox Fox.Flow Fox.Equivalence Fox.Portable.Linked

open TestSupport (expect)

#print axioms Composition.together_iff

private def pair : IO (Flow.Model × Flow.Model) := do
  let dir : System.FilePath := "scientific-guide/uncertainty/substitution"
  let read := fun name => IO.FS.readFile (dir / "paired" / name)
  let src ← read "via-relay.fox"
  let flow := src.replace "  link Sale.Packing.Prepare"
    "  use Shipping.Relay as Notice finish Sent
  link Sale.Packing.Prepare" |>.replace "  check possible(finished)"
    "  offer Notice.Store.Receive(parcel = \"X\")
  check possible(finished)"
  let common := [flow, ← read "sale.fox", ← read "relay.fox", ← read "types.fox"]
  let build := fun pack => IO.ofExcept ((common ++ [pack]).mapM Parser.parse >>= bindTrees)
  let (a,_) ← build (← read "pack.fox")
  let (b,_) ← build (← IO.FS.readFile (dir / "pack.fox"))
  return (a,b)

def main : IO Unit := do
  let (a,b) ← pair
  let some (parts,proof) := Components.prove a b | throw (IO.userError "component closure failed")
  expect (parts.map (·.participants) == [["Sale","Relay","Pack"],["Notice"]] &&
    parts.map (·.states) == [3,2] && parts.map (·.transitions) == [6,2]) "wrong local counts"
  let .checked cases edges _ := explore (CaseClosure.graph a b)
    | throw (IO.userError "whole case did not close")
  expect (cases.length == 6 && edges == 18 && cases.all proof.val) "whole-case state omitted"
  let owner := Components.partition a
  let graph := Components.graph a b owner
  let start := Composition.blank a
  let notice := (owner "Notice",Components.project owner (owner "Notice") start)
  let some (_,rows) := exploreTogether graph [notice] | throw (IO.userError "missing local graph")
  expect (rows.val.length == 5 && Components.fits a owner rows.val start) "missing initial state"
  -- The first root can be closed while the second root is entirely absent.
  let partialRows := rows.val.filter (fun z => z.1 != owner "Notice")
  expect (graph.check partialRows && !Components.fits a owner partialRows start) "omitted root accepted"
  expect (!graph.check (notice :: partialRows)) "missing successor accepted"
  let bad : Slot := {state := ⟨"Sent",[("parcel",.num (-1))]⟩}
  expect (!graph.valid (owner "Notice",[("Notice",bad)])) "anonymous key accepted"

  let some sale := a.offers.find? (·.1 == "Sale") | throw (IO.userError "missing Sale")
  let some send := a.offers.find? (·.1 == "Notice") | throw (IO.userError "missing Notice")
  let splitGraph := Components.graph a b id
  expect ((splitGraph.next splitGraph.start sale).isNone) "link crossing a partition accepted"
  let xs := [Input.mk 0 0 send,⟨1,10^30,sale⟩,⟨1,0,sale⟩,⟨0,0,sale⟩]
  for m in [a,b] do
    let (answers,last) := turns (attempt m) (initial m 2) xs
    let [.ok first,.ok second,.ok retry,.ok final] := answers
      | throw (IO.userError "unexpected error on replay")
    expect (first.committed && second.committed && !retry.committed && final.finished &&
      Composition.covered proof.val last) "replay escaped the checked projections"
    expect (first.requests.map Prod.fst == ["Notice"] && second.requests.map Prod.fst == ["Pack"] &&
      retry.requests.isEmpty && final.requests == second.requests) "wrong relay work"
  let changed := {b with capacities := [("Desk",1,[("Notice","Sent")])]}
  expect ((Components.prove a changed).isNone) "different shared limits accepted"
  -- Each call commits in isolation. With one queue slot the first one
  -- through wins, even though their indices are distinct.
  let x : Input := ⟨0,0,send⟩
  let y : Input := ⟨1,0,send⟩
  let joint := initial changed 2
  for (first,second) in [(x,y),(y,x)] do
    let (.ok yes,held) := attempt changed joint first | throw (IO.userError "bad first call")
    let (.ok no,still) := attempt changed held second | throw (IO.userError "bad second call")
    expect (yes.committed && !no.committed && no.requests.isEmpty && held == still &&
      !Composition.together changed joint first second) "a single slot was spent twice"
  let two := {changed with capacities := [("Desk",2,[("Notice","Sent")])]}
  expect (Composition.together two joint x y && Composition.together changed joint x ⟨1,0,sale⟩)
    "independent cases should fit together"
  -- Pairwise agreement at a single snapshot does not scale to a group.
  let three := initial two 3
  let third := {x with index := 2}
  let (_,held) := attempt two three third
  expect (Composition.together two three x y && Composition.together two three x third &&
    Composition.together two three y third && !Composition.together two held x y)
    "admission must be checked again after another case commits"
  -- Even separate children expose one another through the returned case.
  let z : Input := ⟨0,0,sale⟩
  let (lr,afterLR) := turns (attempt changed) joint [x,z]
  let (rl,afterRL) := turns (attempt changed) joint [z,x]
  let [.ok first,.ok _] := lr | throw (IO.userError "bad relay order")
  let [.ok _,.ok second] := rl | throw (IO.userError "bad notice order")
  expect (afterLR == afterRL && first.records != second.records &&
    !Composition.together changed joint x z) "equal final populations hid an intermediate change"
  let mixed : Delivery := ("Sale",⟨sale.2.tag,[("parcel",Build.keyArg "X"),("label",Build.keyArg "Y")]⟩)
  let left := {a with offers := mixed :: a.offers}
  let right := {b with offers := mixed :: b.offers}
  expect ((Components.prove left right).isNone) "different collection requests accepted"
  let (.ok l,p) := attempt left (initial left 1) ⟨0,0,mixed⟩ | throw (IO.userError "invalid purchase")
  let (.ok r,q) := attempt right (initial right 1) ⟨0,0,mixed⟩ | throw (IO.userError "invalid purchase")
  expect (p == q && l.committed && r.committed && l.requests.isEmpty && r.requests.length == 1)
    "mixed labels should change the work alone"
  IO.println "A relay and a notice desk close separately. All roots and every delivery are required."
