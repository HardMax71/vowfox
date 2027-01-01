import Fox.CLI.LiveLayout.Proof

open Lean (toJson Json)
open Fox Fox.Migration Fox.Migration.Review Fox.CLI.LiveReview

#print axioms Verdict.stopped
#print axioms Verdict.eligible
#print axioms Passed.roster
#print axioms Submitted.roster
#print axioms CLI.LiveReview.eligible
#print axioms certificate_eligible
#print axioms CLI.LiveLayout.Inputs.covers
#print axioms CLI.LiveLayout.Inputs.message
#print axioms CLI.LiveLayout.Inputs.wake
#print axioms CLI.LiveLayout.Inputs.undo
#print axioms CLI.LiveLayout.Inputs.unbounded
#print axioms CLI.LiveLayout.eligible

private def reviewed : Rows.Batch (Row Nat) :=
  ⟨⟨"Policy",3,"v1"⟩,[("A",⟨5,"a",7⟩),("B",⟨5,"b",8⟩)]⟩

private def current := {reviewed with rows := reviewed.rows.reverse}
private def target : Cohort.Edition := ⟨"Policy",4,"v2"⟩
private def accept : Inspect (fun _ : Nat => True) :=
  fun key _ => .inr ⟨toJson key,trivial⟩

-- The second inspection stops after the first has produced a proof.
-- Supply even the fields that only a successful review should produce.
private def stopLast (pending : Bool) : Inspect (fun _ : Nat => True) :=
  fun key row => if key == "B" then accept key row else
    .inl (held "stop" pending (Json.mkObj [("status",toJson "eligible"),("exitCode",toJson 0),
      ("replacement",toJson "forged"),("reason",toJson "approved"),("rootCaseId",toJson key)]))

private def reviewRows (inspect : Inspect (fun _ : Nat => True))
    (ids := ["A","B"]) (now := current) (make : Unit → Check Json := fun _ => .ok (toJson "issued"))
    (unused : Unit → Check (List String) := fun _ => .ok []) (edition := target) : Check Json := do
  let v ← gate ids edition reviewed now inspect make unused
  let v := {v with guarded := true, gap := some (toJson 7), entitlements := some (toJson "rights")}
  return (v.result true).command "migrate" "batch"

private def field (j : Json) (name : String) := (j.getObjVal? name).toOption

private def stopped (pending : Bool) : Bool := Id.run do
  let .ok j := reviewRows (stopLast pending) (make := fun _ => .error "must not run") | return false
  return field j "status" == some (toJson (if pending then "inconclusive" else "retained")) &&
    field j "exitCode" == some (toJson (if pending then 3 else 1)) &&
    field j "reason" == some (toJson "stop") && field j "rootCaseId" == some (toJson "A") &&
    field j "replacement" == none

#guard stopped false
#guard stopped true

private def approvedAll : Bool := Id.run do
  let .ok j := reviewRows accept | return false
  return field j "status" == some (toJson "eligible") && field j "installed" == some (toJson false) &&
    field j "checks" == some (toJson ["B","A"]) && field j "roster" == some (toJson ["A","B"]) &&
    field j "replacement" == some (toJson "issued") && field j "expectedEdition" == some (toJson 3)

#guard approvedAll

private def missing : Bool := Id.run do
  let .ok j := reviewRows accept (unused := fun _ => .ok ["Pay"]) | return false
  return field j "status" == some (toJson "inconclusive") && field j "replacement" == none

#guard missing

private def failed (result : Check Json) := result.toOption.isNone
#guard failed (reviewRows accept [])
#guard failed (reviewRows accept ["A"," "])
#guard failed (reviewRows accept ["A","A"])
#guard failed (reviewRows accept (now := {current with rows := current.rows.take 1}))
#guard failed (reviewRows accept (edition := reviewed.edition))
#guard failed (reviewRows accept (unused := fun _ => .error "unresolved"))
#guard failed (reviewRows accept (make := fun _ => .error "failed on the last row"))
#guard failed (reviewRows accept (now := {current with
  rows := [("A",⟨5,"a",7⟩),("B",⟨5,"changed",8⟩)]}))

-- A finite first port must not hide an open last field on the next port.
private def policy (last : Domain) : Program :=
  { name := "Budget", types := [("Amount",.number 0 1),("Ref",last)]
    events := [("Close",[]),("Pay",[("amount","Amount"),("ref","Ref")])] }

private def enumerated (d : Domain) := CLI.Diff.Exact.alphabet (policy d)
#guard (enumerated .key).toOption.isNone
#guard (enumerated .instant).toOption.isNone
#guard (enumerated (.number 2 3)).toOption.any fun es =>
  es.contains .wake && es.contains (Equivalence.Ordinary.message "Pay"
    [("amount","Amount"),("ref","Ref")] [1,3])

def main : IO Unit := do
  IO.println "Checked live approval, stop diagnostics, freshness and replacement failures."
