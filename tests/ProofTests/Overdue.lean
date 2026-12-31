import Fox.Equivalence.Alphabet
import Fox.Equivalence.Overdue

open Fox Fox.Equivalence

private def load (source : String) : IO Program :=
  IO.ofExcept (Parser.parse source >>= compile)

private def waiting (age : Nat) : Overdue.Saved := (⟨{tag := "Waiting"},[]⟩,age)

def main : IO Unit := do
  let src ← IO.FS.readFile "docs/examples/handoff.fox"
  let base ← load (src.replace "5min" "10000ms")
  let es := Ordinary.events base
  let a := Prepared.machine base
  let mut safe := 0
  for d in [5000,9000,9998,9999,10001,10002,11000,15000] do
    let b := Prepared.machine (← load (src.replace "5min" s!"{d}ms"))
    for age in [0,1,4999,5001,9900,9999,10000,10001,10002,15002] do
      let root := waiting age
      let receipt := Overdue.prove a b es root
      if age ≤ max 10000 d then
        if receipt.isSome then throw <| IO.userError "admitted a live deadline"
        let k := max age (min 10000 d + 1)
        if Ordinary.call a root.1 (k,.wake) = Ordinary.call b root.1 (k,.wake) then
          throw <| IO.userError s!"lost witness at age {age}, later age {k}"
      else
        let some (_,_,h) := receipt | throw <| IO.userError "expired job was not covered"
        have _ := Overdue.remaining h.down
        have _ := Overdue.soundFrom h.down
        safe := safe + 1
        for e in es.attach do
          for dt in [0,1,10^30] do
            let some (result,t) := Overdue.step a es root (dt,e)
              | throw <| IO.userError "missing turn"
            let some (other,u) := Overdue.step b es root (dt,e)
              | throw <| IO.userError "missing target turn"
            unless decide (other = result) && decide (u = t) && t.2 == 0 &&
                t.1.current.tag == "Queued" && result.2.2.isNone do
              throw <| IO.userError "lost order or expiry"
  unless safe == 17 do throw <| IO.userError "wrong number of expired jobs"

  let b := Prepared.machine (← load (src.replace "5min" "5000ms"))
  let root := waiting 10001
  let flip := (src.replace "5min" "5000ms").replace "5000ms -> Queued emit Human.Assign"
      "5000ms -> Queued"
  let dropped := Prepared.machine (← load (flip.replace "5000ms must commit Queued requests exactly [Human.Assign]"
    "5000ms must commit Queued requests exactly []"))
  if (Overdue.prove a dropped es root).isSome then throw <| IO.userError "lost work on expiry"
  -- An abstract reversible expiry would permit undo back to Waiting at
  -- age zero. An overdue first call is insufficient for this continuation.
  let reversible := fun m : Ordinary.Model => {m with canUndo := true, reversible := fun _ e => e.tag == "after"}
  if (Overdue.prove (reversible a) (reversible b) (.undo :: es) root).isSome then
    throw <| IO.userError "ignored a restored clock"
  -- A misconfigured handler unable to return a turn is never evidence.
  let missing := {b with expiry := none}
  if (Overdue.prove missing missing es root).isSome then
    throw <| IO.userError "two undefined calls do not agree"
  IO.println "Seventeen expired jobs passed. The other 63 have concrete future clock differences."
