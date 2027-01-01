import Fox.Migration.Branches
import Fox.Migration.Population
import Fox.CLI.LiveLayout

open Fox Fox.Equivalence Fox.Migration

-- The second round follows only if every other value is excluded.
private def x := Expr.var "event_round"
private def y := Expr.var "event_other"
private def rangeFacts (hi : Int) : Relations.Facts :=
  [(.op (.cmp .lt) x (.num 1),false),(.op (.cmp .lt) x (.num (hi+1)),true),(.op (.cmp .eq) x (.num 1),false)]

#guard !Relations.forcesEqual (rangeFacts 2) x (.num 2)
#guard Relations.fixedByCuts (rangeFacts 2) x (.num 2)
#guard Outputs.value (rangeFacts 2) (.num 2) x
#guard !Outputs.value (rangeFacts 3) x (.num 2)
#guard !Outputs.value ((Expr.op (.cmp .eq) y (.num 3),false) :: rangeFacts 3) x (.num 2)
#guard Outputs.value ((Expr.op (.cmp .eq) x (.num 3),false) :: rangeFacts 3) x (.num 2)
#guard !Outputs.value (rangeFacts 2) x (.num 1)

-- Dropping the forward check would allow the wrong destination. The
-- old record alone cannot distinguish Appeal from Duplicate.
private def inverse : Coordinates.Templates := fun _ => ⟨"Waiting",[("round",.num 2)]⟩
private def rules : Guarded.Rules :=
  [⟨"Waiting",.op (.cmp .eq) (.var "state_round") (.num 2),⟨"Appeal",[]⟩⟩]
private def genuine (t : Record) :=
  Guarded.proves (Guarded.choices rules (Coordinates.convert inverse t)) id t .yes
#guard Coordinates.convert inverse ⟨"Appeal",[]⟩ = Coordinates.convert inverse ⟨"Duplicate",[]⟩
#guard genuine ⟨"Appeal",[]⟩
#guard !genuine ⟨"Duplicate",[]⟩

private def file (r : Int) : Record := ⟨"Waiting",[("round",.num r)]⟩
private def split : FrameMap.Map := Guarded.forward
  (⟨"Waiting",.op (.cmp .eq) (.var "state_round") (.num 1),⟨"Initial",[]⟩⟩ :: rules)
private def done : Record := ⟨"Done",[]⟩
private def stack := Adjacent.accepts (fun _ => true) split

-- Popping from Done to either round changes stage in both editions.
-- A direct switch from one round to the other resets only the new clock.
#guard stack ⟨file 1,[done,file 2]⟩
#guard stack ⟨file 1,[file 1,done]⟩
#guard !stack ⟨file 1,[file 2]⟩
#guard !stack ⟨done,[file 1,file 2]⟩

-- A rename can preserve the current stage while losing an older one.
private def collapse : Layout := ⟨[("Waiting","Done")],[]⟩
private def keep : Layout := ⟨[],[]⟩
private def saved (undo : List Record) : Saved :=
  ⟨{state := done},undo,7,[],[]⟩

#guard (Population.checked collapse keep (saved [])).isSome
#guard (Population.checked collapse keep (saved [file 1])).isNone
#guard (Population.checked keep keep (saved [file 1,done,file 1])).isSome

#print axioms restore_records
#print axioms Relations.fixed_value
#print axioms Invariant.committed
#print axioms Ports.decision
#print axioms Adjacent.safe
#print axioms Branches.safe
#print axioms Branches.recoverAfter
#print axioms CLI.LiveLayout.complete

def main : IO Unit := do
  IO.println "Excluded values, forward recovery and every adjacent undo pair checked."
