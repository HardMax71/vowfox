import Fox.CLI.LiveReview
import Fox.CLI.Pack
import Fox.Migration.JournalCheck

/- Certificates are data. Never load a source, a path or a purported
   proof from the certificate. Read the two approved plans and the
   current roster independently, and compare the entire proposed value. -/
namespace Fox.CLI.ReviewCertificate
open Lean (toJson Json)
open Recorded Fox.Migration

inductive Protocol where
  | ordinary | journal | linked
  deriving DecidableEq

private def name : Protocol → String
  | .ordinary => "ordinary"
  | .journal => "journal"
  | .linked => "linked"

private def certificate (k : Protocol) (before after snapshot replacement : Json)
    (compared : Bool) : Result :=
  {text := "Replacement ready for independent verification.", status := "eligible"
   details := Json.mkObj ([("format",toJson s!"vowfox.{name k}-review/1"),
     ("before",before),("after",after),("snapshot",snapshot),("replacement",replacement),
     ("installed",toJson false),("certified",toJson false),("contractsCompared",toJson false)] ++
     if compared then [("sourceCompared",toJson true)] else [])}

private def input : LiveReview.Input → Protocol × Json
  | .inl r => (if journaled r.program then .journal else .ordinary,
      Pack.encode r.snapshot.source r.snapshot.libraries)
  | .inr (s,files,_) => (.linked,Pack.encode s files)

def issue (a b : LiveReview.Input) (snapshot : Json)
    (v : LiveReview.Verdict (LiveReview.Submitted a b snapshot none)) (compared := false) : Check Result := do
  let .inr offer := v.decision | return v.result compared
  let (k,l) := input a
  let (other,t) := input b
  unless k = other do throw "Incompatible review protocols."
  return certificate k l t snapshot offer.val.replacement compared

private def snapshot (plan : Json) : Check Snapshot := do
  return ⟨← readAs plan "source",← readAs plan "dependencies"⟩

private def replacement {P} (v : LiveReview.Verdict P) : Check Json :=
  match v.decision with
  | .inl stop => .error stop.result.text
  | .inr offer => .ok offer.val.replacement

-- Ordinary and linked checks recompute their own closure or structural
-- proof. A failed search or a witness can never validate the proposal.
private def reproduce (before after raw : Json) (ids : List String) : Check (Protocol × Json) := do
  let keys := ["roster","targetEdition","reviewed","current"]
  let number ← readAs raw "targetEdition"
  let left ← raw.getObjVal? "reviewed"
  let right ← raw.getObjVal? "current"
  let s ← snapshot before
  let t ← snapshot after
  let shape := fun (a b : DecisionPolicy) => do
    fieldsOnly raw keys
    unless (← Diff.sourceShape s a.program.name) == (← Diff.sourceShape t b.program.name) do
      throw "Process or type declarations differ."
  match ← Pack.load before, ← Pack.load after with
  | .journal a j old,.journal b l new =>
    shape a b
    let prior ← LiveReview.readJournal a j old ids left
    let current ← LiveReview.readJournal a j old ids right
    let issued ← JournalCheck.check ids a.program j b l ⟨b.program.name,number,new⟩ prior current
    return (.journal,LiveReview.replacementRows number issued.val)
  | .ordinary a,.ordinary b =>
    shape a b
    let key := fun (x : Snapshot) => toString (hash (x.source,x.libraries))
    let review ← LiveReview.ordinary a b (key s) (key t) none ids number left right
    return (.ordinary,← replacement review)
  | .flow a,.flow b =>
    fieldsOnly raw ("populationId" :: keys)
    let process := (← Parser.parse s.source).word 1
    unless process == (← Parser.parse t.source).word 1 do throw "Flow names differ."
    let review ← LiveReview.linked a b process (← readAs raw "populationId") ids number left right
    return (.linked,← replacement review)
  | _,_ => throw "Incompatible review protocols."

def verify (before after raw artefact : Json) (source : Option Json := none) : Check Result := do
  if let some original := source then LiveReview.checkSource original raw
  let ids ← readAs raw "roster"
  let (k,rows) ← reproduce before after raw ids
  let expected := certificate k before after raw rows source.isSome
  -- The original input filename is informational. Never open it.
  let label : String ← readAs artefact "file"
  let report := expected.command "migrate" label
  unless report.compress == artefact.compress do
    throw "Certificate differs from the approved plans, snapshot or checked replacement."
  return {text := "Verified complete replacement. No changes installed.", status := "verified"
          details := Json.mkObj [("scope",toJson s!"typed {name k} replacement"),("roster",toJson ids),
      ("replacement",rows),("sourceCompared",toJson source.isSome),("installed",toJson false),("contractsCompared",toJson false)]}

end Fox.CLI.ReviewCertificate
