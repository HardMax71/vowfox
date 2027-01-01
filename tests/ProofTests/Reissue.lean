import Fox.Migration.Reissue
import Fox.Portable.Call

open Fox Fox.Migration Fox.Migration.Review Fox.Portable Fox.Portable.Receipts

private def opening := json% {
  scope: {caseId: "A", edition: "1"}, history: [],
  id: "open", revision: 0, event: {port: "Desk.Start", fields: {job: "J", total: 12}}}

def main : IO Unit := do
  let src ← IO.FS.readFile "docs/examples/printing.fox"
  let policy ← IO.ofExcept (prepare src [])
  let .journal p j old := policy | throw <| IO.userError "expected a journal"
  let prior ← IO.ofExcept (policy.decide opening)
  let wire ← IO.ofExcept (prior.getObjVal? "checkpoint")
  let root ← IO.ofExcept (load p j ⟨"A","1",old⟩ wire)
  -- Same visible state, different replay or adjustment history.
  let book := root.1
  unless book ≠ {book with accepted := []} ∧ book ≠ {book with credits := [("extra",1)]} do
    throw <| IO.userError "book equality discarded accepted commands or credits"
  let row : Row SavedBook := ⟨1,wire.compress,root⟩
  let current : Rows.Batch (Row SavedBook) :=
    ⟨⟨p.program.name,1,old⟩,[("A",row)]⟩
  let target : Cohort.Edition := ⟨p.program.name,2,old⟩
  let issued ← IO.ofExcept (Reissue.batch p j target current)
  let [("A",⟨1,saved⟩)] := issued | throw <| IO.userError "wrong case or revision"
  let copy ← IO.ofExcept (load p j (Reissue.scope target "A") saved)
  unless copy = root do throw <| IO.userError "lossy reload"
  for wrong in [Reissue.scope target "B",⟨"A","1",old⟩,⟨"A","2","other"⟩] do
    unless (load p j wrong saved).toOption.isNone do throw <| IO.userError "scope changed"
  -- A malformed decoded row bypasses the normal input checks here to
  -- exercise the output boundary. There is no receipt for the extra amount.
  let bad := { row with root := ({ root.1 with credits := [("unknown",1)] }, root.2) }
  for rows in [[("A",row),("B",bad)],[("B",bad),("A",row)]] do
    let .error why := Reissue.batch p j target {current with rows}
      | throw <| IO.userError "issued a partial replacement"
    unless why == "wrong number of receipt amounts" do throw <| IO.userError why
  IO.println "Scoped journal replacement round-trips. One failed save blocks the whole batch."
