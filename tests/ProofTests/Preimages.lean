import Fox.CLI.Counterexample

open Fox Fox.Migration Fox.Equivalence Fox.Migration.Preimage

-- The two calls use the same field name. A wake occupies the middle slot.
private def draft : Paths.Trial := ⟨"London",[(0,"Quote"),(300001,"after"),(0,"Discount")],.yes,none,false⟩
private def examplePlan : Program :=
  {name := "Plan",events := [("Quote",[("units","U")]),("Discount",[("units","U")])]}
private def assignment : Assignment :=
  [(History.slot 0 "units",9000),(History.slot 1 "units",666),(History.slot 2 "units",1223)]
private def quote : Record := ⟨"Quote",[("units",.num 9000)]⟩
private def discount : Record := ⟨"Discount",[("units",.num 1223)]⟩
#guard match draft.word examplePlan assignment with
  | [(0,.event a),(300001,.wake),(0,.event b)] => a == quote && b == discount
  | _ => false

private def p : History.Path :=
  {state := ⟨"Ready",[("net",.op .sub (.var (History.slot 0 "units")) (.var (History.slot 2 "units")))]⟩,
   events := ["Quote","after","Discount"]}
private def earlier := specialise examplePlan p "Invoice" .yes
  ⟨1,.op (.cmp .eq) (.var "state_net") (.num 7777),.reject "Manual"⟩
private def paid : Preimage.Arm := ⟨.yes,.commit ⟨"Sent",[]⟩ []⟩
private def query := conflict (.guarded []) .yes earlier paid
#guard query.holds assignment
#guard !query.holds ((History.slot 2 "units",1224)::assignment)
#guard !(conflict (.guarded []) .no earlier paid).holds assignment

private def work (xs : List Record) : Answer := .commit ⟨"Sent",[]⟩ xs
#guard !(agrees (.guarded []) (work [quote,discount]) (work [discount,quote])).holds []
#guard !(agrees (.guarded []) (work [quote]) (work [quote,quote])).holds []

private def alarm (code : String) : Ordinary.Model where
  run _ _ := some (.reject code)
  reversible _ _ := false
  sameStage _ _ := true
  canUndo := false
  delay _ := some 5
  expiry := some ⟨"after",[]⟩

private def heard := Distinguish.separates (alarm "A") (alarm "B") id Ordinary.start
#guard !heard 5 [(5,.wake)]
#guard heard 5 [(6,.wake)]
#guard !heard 7 [(6,.wake)]
#guard !heard 5 [(5,.wake),(4,.event quote)]
#guard heard 5 [(5,.wake),(5,.event quote)]
#guard !Distinguish.separates (alarm "A") (alarm "A") id Ordinary.start 5 [(6,.wake)]

#print axioms specialise_correct
#print axioms guarded_unique
#print axioms templates_unique
#print axioms conflict_iff
#print axioms Distinguish.refutes

private def refuse (code : String) : Program :=
  {examplePlan with routes := [⟨"fresh","Quote",.op (.cmp .eq) (.var "event_units") (.num 9000),
    .direct 1 (.reject code),true,false,[]⟩]}

-- An unknown or malformed solver reply cannot become a replay. Even a
-- valid model cannot manufacture a witness if the verifier declines it.
def main : IO Unit := do
  let root : Paths.Node := ⟨"id",Ordinary.start,Ordinary.start,0,[],.yes⟩
  let search budget verify ask :=
    CLI.Counterexample.search (refuse "A") (refuse "B") (.guarded []) #[root] budget verify ask
  let refuseAll := fun (_ : String) (_ : Distinguish.Word) => (Except.error Timing.Failure.replay : Except Timing.Failure Lean.Json)
  let missing ← search 4 refuseAll (fun _ => pure #[])
  let failed ← search 4 refuseAll (fun _ => throw (IO.userError "unknown"))
  let model (values : Assignment) : Ask := fun qs => pure (qs.map fun q => Finding.mk q true values)
  let forged ← search 4 refuseAll (model [])
  let rejected ← search 4 refuseAll (model assignment)
  let empty ← search 4 (fun _ _ => .error .noSchedule) (model assignment)
  let unknown ← search 4 (fun _ _ => .error .unknown) (model assignment)
  let exhausted ← search 0 refuseAll (model assignment)
  unless [missing,failed,forged].all (fun s => s.failed && s.attempts == 0 && s.found.isNone) &&
      !rejected.failed && rejected.attempts == 1 && rejected.declined == 1 && rejected.found.isNone &&
      empty.noSchedule == 1 && unknown.clockUnknown == 1 &&
      [empty,unknown].all (fun s => s.declined == 0 && s.attempts == 1 && !s.failed && s.found.isNone) &&
      exhausted.queries == 0 && exhausted.found.isNone do
    throw <| IO.userError "Invalid model, exhausted budget or missing replay mishandled"
  IO.println "Substitution, work order, elapsed ages, solver failures and replay checks passed."
