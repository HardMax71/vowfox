import Fox.Migration.Review
import Fox.CLI.Diff.Journal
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
