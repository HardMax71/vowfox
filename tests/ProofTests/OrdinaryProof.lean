import Fox.Portable.OrdinaryProof

open Fox Fox.Portable

private def request (lo hi : Nat) := json% {
  state: "Waiting", fields: {attempt: 1}, event: "Desk.Retry",
  ageRangeMs: {min: $(Lean.toJson lo), max: $(Lean.toJson hi)}}

private def lateWork := json% [
  {port: "AI.Cancel", fields: {attempt: 1}}, {port: "People.Assign", fields: {}}]

-- The final rejection alone would lose the handoff ordered by the timeout.
private def lateReply := json% {
  decision: "reject", reason: "Closed", state: "Queued", fields: {}, stack: [],
  answers: [{decision: "commit", state: "Queued", fields: {}, requests: $lateWork},
            {decision: "reject", reason: "Closed"}],
  requests: $lateWork, ageRangeMs: {min: 0, max: 0}, wakeInRangeMs: null}

def main : IO Unit := do
  let src ← IO.FS.readFile "docs/examples/deadline.fox"
  let policy ← IO.ofExcept (prepare src [])
  let .ordinary p := policy | throw <| IO.userError "expected an ordinary policy"
  for explain in [false,true] do
    let late := request 300001 400000
    let response ← IO.ofExcept (policy.decide late explain)
    let (rendered,t) ← IO.ofExcept (CLI.decideTurn p explain late)
    let expected ← if explain then do
      let reasons ← IO.ofExcept (response.getObjVal? "explanations")
      let events := (← IO.ofExcept reasons.getArr?).map (·.getObjValD "event")
      unless events == #[json% "after",json% "Desk.Retry"] do
        throw <| IO.userError "explanations did not follow turn order"
      pure <| lateReply.setObjVal! "explanations" reasons
    else pure lateReply
    unless rendered == response && response == expected && t.entered == 400000 do
      throw <| IO.userError s!"lost expiry before refusal: {response}"
    let early ← IO.ofExcept (policy.decide (request 299997 300000) explain)
    unless early.getObjValD "decision" == (json% "commit") &&
        early.getObjValD "wakeInRangeMs" == (json% {min: 1, max: 4}) do
      throw <| IO.userError "deadline equality belongs to the event"
    let .error reason := policy.decide (request 300000 300001) explain
      | throw <| IO.userError "accepted both sides of the deadline"
    unless reason.startsWith "inconclusive:" do throw <| IO.userError reason
  IO.println "A late retry keeps both answers and ordered expiry work. A crossing interval is unresolved."
