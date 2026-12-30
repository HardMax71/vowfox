import Fox.CLI.LiveReview
import Fox.CLI.Pack
import Fox.Migration.JournalCheck

/- Certificates are data. Never load a source, a path or a purported
   proof from the certificate. Read the two approved plans and the
   current roster independently, and compare the entire proposed value. -/
namespace Fox.CLI.JournalCertificate
open Lean (toJson Json)
open Recorded Fox.Migration

private def certificate (before after snapshot replacement : Json) : Result :=
  {text := "Journal replacement ready for independent verification.", status := "eligible"
   details := Json.mkObj [("format",toJson "vowfox.journal-review/1"),
     ("before",before),("after",after),("snapshot",snapshot),("replacement",replacement),
     ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)]}

def issue (a b : LiveReview.Input) (snapshot : Json) (r : Result) : Check Result := do
  if r.code != 0 then return r
  let (.inl left,.inl right) := (a,b) | throw "A certificate requires two standalone journals."
  unless Recorded.journaled left.program && Recorded.journaled right.program do
    throw "A certificate requires two standalone journals."
  let plan := fun (s : Snapshot) => Pack.encode s.source s.libraries
  return certificate (plan left.snapshot) (plan right.snapshot) snapshot
    (← r.details.getObjVal? "replacement")

private def shape (plan : Json) (name : String) := do
  Diff.sourceShape ⟨← readAs plan "source",← readAs plan "dependencies"⟩ name

def verify (before after raw artefact : Json) : Check Result := do
  let .journal a j old ← Pack.load before | throw "Expected an approved journal plan."
  let .journal b l new ← Pack.load after | throw "Expected an approved journal plan."
  unless (← shape before a.program.name) == (← shape after b.program.name) do
    throw "Process or type declarations differ."
  fieldsOnly raw ["roster","targetEdition","reviewed","current"]
  let ids ← readAs raw "roster"
  let number ← readAs raw "targetEdition"
  let prior ← LiveReview.readJournal a j old ids (← raw.getObjVal? "reviewed")
  let current ← LiveReview.readJournal a j old ids (← raw.getObjVal? "current")
  let issued ← JournalCheck.check ids a.program j b l ⟨b.program.name,number,new⟩ prior current
  let replacement := LiveReview.journalReplacement number issued.val
  let expected := certificate before after raw replacement
  -- The original input filename is informational. Never open it.
  let label : String ← readAs artefact "file"
  let report := (expected.json label).setObjVal! "command" (toJson "migrate")
  unless report.compress == artefact.compress do
    throw "Certificate differs from the approved plans, snapshot or checked replacement."
  return {text := "Verified complete journal replacement. No changes installed.", status := "verified"
          details := Json.mkObj [("scope",toJson "typed journal replacement"),("roster",toJson ids),
      ("replacement",replacement),("installed",toJson false),("contractsCompared",toJson false)]}

end Fox.CLI.JournalCertificate
