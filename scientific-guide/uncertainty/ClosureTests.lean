import Fox.Migration.Review
import Fox.CLI.Diff.Journal
import Fox.Equivalence.Alphabet
import Fox.Equivalence.Explore
import Fox.Equivalence.Assumptions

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
open Fox.Equivalence.Symbolic
private def v := Fox.Expr.var "amount"
private def below : Fox.Expr := .op "<" v (.num 5000)
private def through : Fox.Expr := .op "<=" v (.num 4999)
private def redirect (guard : Fox.Expr) : Arms :=
  [(guard,.reject "Small"),(guard.not',.reject "Large")]

#guard compareArms (redirect below) (redirect through)
#guard !compareArms (redirect below) (redirect (.op "<=" v (.num 5000)))
#guard !compareArms (redirect below) (redirect below ++ redirect below)
#guard !compareArms (redirect below) [(below,.reject "Large"),(below.not',.reject "Small")]
#guard compareArms [(.op "and" below through,.reject "Small")] [(below,.reject "Small")]

-- Changing only a source line should not consume the truth-table budget.
private def wide : Arms := (List.range (atomLimit+1)).map fun i =>
  (.op "<" v (.num (Int.ofNat i)),.reject "Wide")
#guard compareArms wide wide
#guard !compareArms wide wide.reverse

#check Fox.Equivalence.Symbolic.sound
#check Fox.Migration.Review.ordinary
#check Fox.Migration.Review.entitlements
#check Fox.Migration.Entitlement.selected
#check Fox.Migration.Entitlement.untouched

section
open Fox.Migration.Entitlement
private def bonus : Rules := [("Credit",⟨"Bonus","points",
  .op ">" (.var "newValue") (.var "oldValue")⟩)]
private def credit (n : Int) : Fox.Record :=
  ⟨"Credit",[("points",.num n),("tier",.num 2)]⟩
private def issue (n : Int) : Fox.Answer := .commit ⟨"Done",[]⟩ [credit n]
example : work bonus (credit 10) (credit 11) = true := by decide
example : work bonus (credit 10) (credit 10) = false := by decide
example : work [] (credit 10) (credit 11) = false := by decide
example : work bonus (credit 10) ⟨"Credit",[("tier",.num 2),("points",.num 11)]⟩ = false := by decide
example : work bonus (credit 10) ⟨"Credit",[("points",.num 11),("points",.num 11)]⟩ = false := by decide
example : answer bonus (issue 10) (.commit ⟨"Done",[]⟩ []) = false := by decide
example : answer bonus (.reject "Late") (.reject "Denied") = false := by decide
-- Moving a credit across the timeout boundary preserves the flattened
-- list of work, yet violates the per-answer obligation.
private def empty : Fox.Answer := .commit ⟨"Done",[]⟩ []
example : Fox.Migration.Entitlement.next bonus (some (([issue 10,empty],0),Ordinary.start))
    (some (([empty,issue 11],0),Ordinary.start)) = none := by decide
end
#check Fox.Migration.Review.linked
#check Fox.Migration.Review.symbolic
#check Fox.CLI.Diff.Receipts.distinct
#check Fox.Migration.Review.journal
#check Fox.Migration.Review.timed
#check Fox.Equivalence.Timed.erasure
#check Fox.Equivalence.Timed.erase_sound
#check Fox.Equivalence.Timed.scheduling
#check Fox.Equivalence.Timed.wake
#check Fox.Equivalence.Timed.fromFresh
end EquivalenceTests

namespace DispatchCheck
open Fox Fox.Flow Fox.Equivalence.Composition

#check guarantee
#check assemble
#check fromFresh
#check Fox.Migration.Review.substitution

-- A parent can attach the same evidence without running the child again.
-- It must still discharge every input and agree on its own resource limit.
private def benches (m : Model) (n : Nat) :=
  {m with capacities := [("Bench",n,[("Pack","Waiting")])]}

private def reuse (a b : Model) (proof : {d : Book // check a b d}) (n : Nat) :
    Option {d : Book // check (benches a n) (benches b n) d} := do
  if ok : parent (benches a n) (benches b n) proof.val then
    return ⟨proof.val, rebind (Bool.and_eq_true_iff.mp proof.property).2 rfl rfl ok⟩
  none

#eval show IO Unit from do
  let src : System.FilePath := "docs/examples/dispatch"
  let overlay : System.FilePath := "scientific-guide/uncertainty/substitution"
  let flow ← IO.FS.readFile (overlay / "flow.fox")
  let common ← [src / "types.fox",src / "sale.fox"].mapM IO.FS.readFile
  let read := fun (dir : System.FilePath) => do
    let pack ← IO.FS.readFile (dir / "pack.fox")
    let .flow p ← IO.ofExcept (Portable.prepare flow (pack :: common))
      | throw (IO.userError "expected dispatch")
    pure p.model
  let a ← read src
  let b ← read overlay
  let some proof := prove a b | throw (IO.userError "missing local proof")
  let d := proof.val
  let sale := summary d "Sale"
  let pack := summary d "Pack"
  unless ((reuse a b proof 2).isSome && (reuse a b proof 3).isSome) do
    throw (IO.userError "shared capacities")
  unless (!parent a (benches b 2) d) do
    throw (IO.userError "unilateral capacity change")
  unless (supports a d (initial a 32)) do
    throw (IO.userError "fresh roster")
  unless (!supports a d #[[("Sale",{}),("Pack",{state := ⟨"Waiting",[]⟩})]]) do
    throw (IO.userError "uncovered slot")
  -- Remove just the private Prepare input. The public offers still fit.
  let sub := [("Sale",sale),("Pack",{pack with inputs := pack.inputs.filter (·.tag != "Warehouse.Prepare")})]
  unless (children a b sub && a.offers.all (covers a sub) && !parent a b sub) do
    throw (IO.userError "missing private delivery")
  -- Omitting the sender's work hides the link from the parent check.
  -- The independent child check must catch the omission.
  let lost := [("Sale",{sale with outputs := []}),("Pack",pack)]
  unless (parent a b lost && !children a b lost) do
    throw (IO.userError "missing output")
  let truncated := [("Sale",sale),("Pack",{pack with states := [{}]})]
  unless (parent a b truncated && !check a b truncated) do
    throw (IO.userError "missing state")
  let wide := fun (m : Model) =>
    {m with offers := ("Pack",⟨"Warehouse.Packed",[("parcel",.num (keyValue "\"Y\""))]⟩) :: m.offers}
  unless (!parent (wide a) (wide b) d && (prove (wide a) (wide b)).isNone) do
    throw (IO.userError "widened public input")
  unless (!concrete {state := ⟨"Waiting",[("parcel",.num (-1))]⟩}) do
    throw (IO.userError "negative key")
  IO.println "Dispatch child proofs rebound at two and three benches. Incomplete evidence rejected."

end DispatchCheck
