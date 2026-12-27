import Fox.ExtensionProof

open Fox

-- Pin the counterexamples to concrete inputs, including the boundary where a
-- neighboring input is still accepted. These tests use no solver output.
private def exposed (src label : String) (bad : Assignment)
    (healthy : Option Assignment := none) : IO Unit := do
  let tree ← IO.ofExcept (Parser.parse src)
  let (_,_,qs) ← IO.ofExcept (Source.bindTrees [tree])
  let checks := qs.filter (·.label.contains label)
  unless checks.any (fun q => !q.witness && q.formula.holds bad) do
    throw <| IO.userError s!"expected an extension counterexample for {label} at {bad}"
  if let some ok := healthy then
    if checks.any (fun q => q.formula.holds ok) then
      throw <| IO.userError s!"spurious extension counterexample for {label} at {ok}"

def extensionProofTests : IO Unit := do
  let retry ← IO.FS.readFile "docs/examples/retry.fox"
  let send := "emit AI.Draft(ticket, attempt = 1)"
  exposed (retry.replace send (send ++ " " ++ send)) "exchange DraftAttempt" [("event_ticket",1)]
  let cancel := "after 5min -> Queued emit AI.Cancel(ticket, attempt)"
  exposed (retry.replace cancel "after 5min -> Queued") "exchange DraftAttempt"
    [("state_ticket",1),("state_attempt",2)]
  let answer := [("state_ticket",1),("state_attempt",2),("event_ticket",1)]
  exposed (retry.replace "matching ticket, attempt" "matching ticket") "exchange DraftAttempt"
    (("event_attempt",1) :: answer) (some (("event_attempt",2) :: answer))
  let delivery ← IO.FS.readFile "docs/examples/delivery.fox"
  let state := [("state_order",1),("state_due",10)]
  exposed (delivery.replace "event.now > due" "event.now >= due") "commitment Deliver"
    (("event_now",10) :: state) (some (("event_now",11) :: state))
  let exclusive := delivery.replace "deadline due inclusive" "deadline due exclusive"
    |>.replace "event.now > due" "event.now >= due"
  exposed exclusive "commitment Deliver"
    (("event_occurred",10) :: ("event_order",1) :: state)
    (some (("event_occurred",9) :: ("event_order",1) :: state))
  let printing ← IO.FS.readFile "docs/examples/printing.fox"
  let narrow := printing.replace "always state.left <= state.total"
    "always state.left <= state.total and state.left <= 99998"
  let balance := [("state_left",99998),("otherCredits",0)]
  exposed narrow "journal Produce Printing amend"
    (("state_total",99998) :: ("quantity",99999) :: balance)
  let credits := ("state_total",100000) :: ("receipt",2) :: balance
  exposed narrow "journal Produce Printing correct" (("quantity",1) :: credits)
    (some (("quantity",3) :: credits))
  exposed narrow "journal Produce Printing reverse" credits
  IO.println "Exchange, commitment and journal counterexamples reproduced"
