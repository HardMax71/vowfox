import Fox.Application.Prepared
import Fox.Migration.RouteMap

open Fox

private def denied : Route :=
  ⟨"Waiting","Submit",.yes,.direct 1 (.reject "Closed"),true,false,[]⟩

private def accepted : Route :=
  {denied with handler := .direct 2 (.commit ⟨"Sent",[]⟩ []), reversible := true}

private def arm : Core.Branch := ⟨3,.truth true,.reject "Closed"⟩

-- Deliberately hand-built inputs exercise the total machine theorem,
-- including cases rejected by source validation.
private def agrees (routes : List Route) (expected : Option Answer) (undo := false) :=
  let p : Program := {name := "Dispatch", routes}
  let s : Record := {tag := "Waiting"}
  let e : Record := {tag := "Submit"}
  let prepared := Prepared.machine p
  prepared.run s e == expected && p.runtime.run s e == expected &&
    prepared.reversible s e == undo && p.runtime.reversible s e == undo

#guard agrees [] none
#guard agrees [{denied with handler := .choose [] none}] none
#guard agrees [{denied with handler := .choose [arm,arm] none}] none
#guard agrees [{denied with domain := .no},accepted] none
#guard agrees [denied,accepted] (some (.reject "Closed"))
#guard agrees [accepted,denied] (some (.commit {tag := "Sent"} [])) true
#guard agrees [{denied with event := "Cancel"},accepted] (some (.commit {tag := "Sent"} [])) true

-- Migration compares all projected rows, including their order and rule locations.
private def source : Program := {name := "Dispatch", routes := [denied,accepted]}
private def renamed : Route :=
  {accepted with state := "Dispatch.Waiting", handler := .direct 2 (.commit ⟨"Dispatch.Sent",[]⟩ [])}

#guard Migration.RouteMap.Compatible ("Dispatch." ++ ·) source
  {source with routes := [{denied with state := "Dispatch.Waiting"},renamed]}
#guard ¬ Migration.RouteMap.Compatible id source {source with routes := [accepted,denied]}
#guard ¬ Migration.RouteMap.Compatible id source
  {source with routes := [denied,{accepted with reversible := false}]}
#guard ¬ Migration.RouteMap.Compatible id source
  {source with routes := [{denied with handler := .direct 7 (.reject "Closed")},accepted]}

#print axioms Prepared.correct
#print axioms Migration.RouteMap.agrees

def main : IO Unit := IO.println "Prepared and reference decisions agree on first match, refusal, ambiguity and undo."
