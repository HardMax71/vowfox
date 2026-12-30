import TestSupport.CLI

namespace CLITests

private def logs (name : String) := s!"docs/examples/replay/{name}"

private def edit (dir : System.FilePath) (name old new : String) : IO String := do
  let target := (dir / name).toString
  IO.FS.writeFile target (← swap (← IO.FS.readFile (logs name)) old new)
  return target

private def removedShipment : IO Unit := IO.FS.withTempDir fun dir => do
  let paid := s!"{dir}/paid.jsonl"
  IO.FS.writeFile paid <| (← lines (logs "orders.jsonl")).headD ""
  let source ← edit dir "orders.fox" " emit Warehouse.Ship(order)" ""
  contains (← vowfox #["check", source] 1) "ShipOnPayment"
  IO.FS.writeFile source (← before (← IO.FS.readFile source) "contracts complete")
  contains (← vowfox #["replay", "--strict", source, logs "orders.json", paid] 1) "observed []"

private def exclusionBlocksExport : IO Unit := IO.FS.withTempDir fun dir => do
  let mapping ← edit dir "orders.json" "\"error\"" "\"exclude\""
  let [first, second] ← lines (logs "orders.jsonl")
    | throw <| IO.userError "orders.jsonl should have two cases"
  let log := s!"{dir}/log.jsonl"
  IO.FS.writeFile log s!"{first}\n{← swap second "paid" "unknown"}\n"
  let files := #[logs "orders.fox", mapping, log]
  contains (← vowfox (#["replay"] ++ files)) "1 matched, 0 disagreed, 1 excluded"
  let exports := s!"{dir}/exports"
  let error ← vowfox (#["replay", "--strict", "--out", exports] ++ files) 1
  contains error "replay excluded 1 case under --strict"
  require (!(← System.FilePath.pathExists exports)) "a refused replay left an export behind"

private def loansWithoutRequests : IO Unit := do
  let report ← vowfox #["replay", logs "loans.fox", logs "loans.json", logs "loans.jsonl"] 1
  contains report "2932 matched, 843 disagreed, 0 excluded"
  contains report "no request list recorded for 11728 events in matching cases"

private def tiesHideDisagreements : IO Unit := IO.FS.withTempDir fun dir => do
  let source := logs "invitations.fox"
  let log := logs "invitations.jsonl"
  let report ← vowfox #["replay", source, logs "invitations.json", log] 1
  contains report "0 matched, 100 disagreed, 0 excluded"
  contains report "100 × Started / Editor.Invite"
  let mapping ← edit dir "invitations.json" "\"ordered\"" "\"exclude\""
  let excluded ← vowfox #["replay", "--strict", source, mapping, log] 1
  contains excluded "0 matched, 2 disagreed, 98 excluded"
  contains excluded "98 × excluded tied timestamps"

private def fulfillmentExport : IO Unit := IO.FS.withTempDir fun dir => do
  let report ← vowfox #["replay", "--strict", "--out", dir.toString, logs "fulfillment.fox",
    logs "fulfillment.json", logs "fulfillment.jsonl"]
  contains report "9 matched, 0 disagreed, 0 excluded, 2 duplicate"
  let exported := s!"{dir}/Orders_Fulfillment.replay.fox"
  contains (← vowfox #["prove", "--strict", exported]) "9 examples passed"
  contains (← IO.FS.readFile exported)
    "emit Desk.Investigate(order = \"D\", attempt = 1) then Refunding"

private def badFulfillment (old new diagnostic : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let log ← edit dir "fulfillment.jsonl" old new
    let files := #[logs "fulfillment.fox", logs "fulfillment.json", log]
    contains (← vowfox (#["replay", "--strict"] ++ files) 1) diagnostic

private def missingOutcomeExclusion : IO Unit := IO.FS.withTempDir fun dir => do
  let log ← edit dir "fulfillment.jsonl" "\"outcome\":\"reject WrongAmount\"," ""
  let mapping ← edit dir "fulfillment.json" "\"missing\": \"error\"" "\"missing\": \"exclude\""
  let error ← vowfox #["replay", "--strict", logs "fulfillment.fox", mapping, log] 1
  contains error "replay excluded 1 case under --strict"

private def undoAndPublication : IO Unit := IO.FS.withTempDir fun dir => do
  let files := #["docs/examples/budget.fox", logs "budget.json"]
  let report ← vowfox (#["replay", "--strict", "--out", dir.toString] ++ files ++ #[logs "budget.jsonl"])
  contains report "1 matched, 0 disagreed, 0 excluded, 1 duplicate"
  let draft := s!"{dir}/Project_Allocation.replay.fox"
  let exported ← IO.FS.readFile draft
  contains exported "at 4ms undo -> Draft(limit = 50, used = 20)"
  contains exported "at 7ms undo -> reject NothingToUndo"
  discard <| vowfox #["check", "--strict", draft]
  let bad ← edit dir "budget.jsonl" "\"units\":20}}" "\"units\":25}}"
  contains (← vowfox (#["replay", "--strict"] ++ files ++ #[bad]) 1)
    "observed [Planning.Apply(units = 20)]"

private def journalRepeatedId : IO Unit := IO.FS.withTempDir fun dir => do
  let files := #[logs "printing.json", logs "printing.jsonl"]
  let report ← vowfox (#["replay", "--strict", "--out", dir.toString, "docs/examples/printing.fox"] ++ files)
  contains report "1 matched, 0 disagreed, 0 excluded, 1 duplicate"
  let book := s!"{dir}/Print_Orders.replay.fox"
  let exported ← IO.FS.readFile book
  contains exported "history Recorded1"
  contains exported
    "\"b\" at 2 correct \"a\" by Press to 2 -> Printing(job = \"J\", total = 12, left = 10)"
  contains exported "\"b\" at 2 correct \"a\" by Press to 2 -> reject Duplicate"
  discard <| vowfox #["check", "--strict", book]
  let again := dir / "again"
  discard <| vowfox (#["replay", "--strict", "--out", again.toString, book] ++ files)
  contains (← IO.FS.readFile (again / "Print_Orders.replay.fox")) "history Recorded2"

private def badJournal (old new diagnostic : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let bad ← edit dir "printing.jsonl" old new
  contains (← vowfox #["replay", "docs/examples/printing.fox", logs "printing.json", bad] 1) diagnostic

def replay : List Case := [
  ("removed shipment", removedShipment),
  ("exclusion blocks strict export", exclusionBlocksExport),
  ("loans without requests", loansWithoutRequests),
  ("ties hide disagreements", tiesHideDisagreements),
  ("fulfillment export", fulfillmentExport),
  ("wrong refund amount", badFulfillment
    "\"Payments.Refund\",\"fields\":{\"order\":\"B\",\"amount\":19.99"
    "\"Payments.Refund\",\"fields\":{\"order\":\"B\",\"amount\":10.00"
    "amount = 10.00)], observed [Payments.Refund(order = \"B\", amount = 19.99)]"),
  ("wrong attempt outcome", badFulfillment
    "\"outcome\":\"reject WrongAttempt\"" "\"outcome\":\"Refunding\""
    "Depot.Stopped, expected Refunding, observed reject WrongAttempt"),
  ("missing outcome", badFulfillment
    "\"outcome\":\"reject WrongAmount\"," "" "missing outcome for refunded"),
  ("missing outcome exclusion", missingOutcomeExclusion),
  ("undo and publication", undoAndPublication),
  ("journal repeated id", journalRepeatedId),
  ("missing journal revision", badJournal "\"revision\":0," "" "missing journal revision"),
  ("missing journal id", badJournal "\"id\":\"open\"," "" "missing journal id"),
  ("invalid journal id", badJournal "\"id\":\"open\"" "\"id\":\"bad id\"" "invalid key in id"),
  ("invalid receipt", badJournal
    "\"receipt\":\"a\"" "\"receipt\":\"bad id\"" "invalid key in receipt"),
  ("unknown authority", badJournal
    "\"actor\":\"Press\"" "\"actor\":\"Other\"" "unknown authority Other"),
  ("reused delivery", badJournal
    "\"atMs\":5,\"name\":\"fix\",\"id\":\"b\",\"revision\":2"
    "\"atMs\":5,\"name\":\"fix\",\"id\":\"b\",\"revision\":4" "delivery ID reused"),
  ("wrong duplicate outcome", badJournal "\"reject Duplicate\"" "\"Printing\""
    "expected Printing, observed reject Duplicate"),
  ("conflicting id", badJournal "\"name\":\"void\",\"id\":\"v\"" "\"name\":\"void\",\"id\":\"b\""
    "observed reject ConflictingId")
]

end CLITests

def main : IO UInt32 := CLITests.runCases (pure CLITests.replay)
