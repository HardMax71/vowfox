import Fox.Migration.Pending
import Fox.Equivalence.Explore

open Fox Fox.Flow Fox.Portable.Linked Fox.Equivalence

-- A and B initially tie. Each handoff starts a second wait with a reminder.
private def desks (wait : String) (remind := true) (period := "1min") : IO Flow.Model := do
  let dir : System.FilePath := "scientific-guide/uncertainty/followup"
  let flow ← IO.FS.readFile (dir / "flow.fox")
  let start ← IO.FS.readFile (dir / "start.fox")
  let child ← IO.FS.readFile (dir / "handoff.fox")
  let desk := (child.replace "5min" wait).replace "1min" period
  let desk := if remind then desk else
    (desk.replace " emit Human.Remind" "").replace "[Human.Remind]" "[]"
  let .flow p ← IO.ofExcept (Portable.prepare flow [start,desk]) | throw (IO.userError "expected flow")
  return p.model

def main : IO Unit := do
  let a ← desks "5min"
  let b ← desks "4min"
  let openJob : Input := ⟨0,0,"Start",⟨"Desk.Open",[]⟩⟩
  let before ← IO.ofExcept (accept a (initial a 1) openJob)
  let root ← IO.ofExcept (accept a before {Pending.wake (0,"A") with delay := 300001})
  let wake := Pending.wake (0,"B")
  let waiting ← IO.ofExcept (accept a root wake)
  let check := fun m p => (Followup.graph a m 1).rooted (Followup.start a p)
  let .checked states edges ok := explore (check b root)
    | throw (IO.userError "the pending wake must lead to a timed continuation")
  unless states.length == 5 && edges == 25 do throw (IO.userError "missed a follow-up")
  for s in states do
    if (check b root).check (states.erase s) then throw (IO.userError "incomplete graph accepted")
  let missing ← desks "4min" false
  let slower ← desks "4min" true "2min"
  let later ← desks "6min"
  for (m,p) in [(b,before),(missing,root),(missing,waiting),(slower,root),(later,root)] do
    if let .checked .. := explore (check m p) then throw (IO.userError "different future accepted")
  let close : Input := ⟨0,60000,"A",⟨"Desk.Close",[]⟩⟩
  let last ← IO.ofExcept (accept a waiting close)
  let .checked .. := explore (check b last) | throw (IO.userError "nonzero live age lost")
  let late := {Pending.wake (0,"A") with delay := 60001}
  let (.ok oldReply,oldPop) := attempt a waiting late | throw (IO.userError "lost old wake")
  let (.ok newReply,newPop) := attempt missing waiting late | throw (IO.userError "lost new wake")
  unless oldPop = newPop && oldReply.requests == [("A",⟨"Human.Remind",[]⟩)] &&
      newReply.requests.isEmpty do throw (IO.userError "missing work witness")
  let slow := {wake with delay := 10^30}
  let xs := [slow,openJob,wake,close,slow]
  have _ := Followup.soundFrom (root := root) ok xs
  let ([.error _,.error _,.ok _,.ok answer,.ok reminder],_) := turns (attempt b) root xs
    | throw (IO.userError "wrong lock or deadline")
  unless Pending.readings b #[answer.records] == [[none,none,some 1]] &&
      reminder.requests == [("B",⟨"Human.Remind",[]⟩)] && reminder.finished do
    throw (IO.userError "lost the retained clock or delayed work")
  IO.println "A forced wake preserves later deadlines, retained ages and reminder work."
