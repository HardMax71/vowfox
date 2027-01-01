import Fox.CLI.Counterexample

open Fox Fox.Migration Fox.Equivalence Fox.Migration.Iteration

#print axioms shift_step
#print axioms checked_iff
#print axioms cut_valid
#print axioms cut_excludes
#print axioms Accelerate.expanded_length
#print axioms RunPair.expanded_length
#print axioms RunPair.intervals

private def x := Expr.var "state_x"
#guard shift "x" (.op .sub x (.num 3)) == some (-3)
#guard shift "x" (.op .add (.num 6) x) == some 6
#guard shift "x" (.op .mul x (.num 2)) == none
#guard shift "x" (.op .add x (.var "event_units")) == none
#guard shift "x" (.num 0) == none

private def pairWord : Distinguish.Word := [(5,.wake),(5,.undo),(5,.wake)]
#guard (RunPair.expandBoth pairWord 0 250 261).map List.length == some 512
#guard (RunPair.expandBoth pairWord 0 250 262).isNone
#guard (RunPair.expandBoth pairWord 2 3 4).isNone
#guard (RunPair.expandBoth pairWord 0 2 (10^80)).isNone

private def stop := Expr.op (.cmp .ne) index (.num 5)
private def size (n : Int) : Assignment := [("loop_count",n)]
#guard valid stop (size 9) 0 && valid stop (size 9) 8
#guard firstBad stop (size 9) 9 == some 5
#guard !(cut stop 5 3).holds (size 9)
#guard (cut stop 5 3).holds (size 4)
#guard firstBad stop (size 5) 5 == none
#guard (Accelerate.expand [(0,.wake)] 0 513).isNone
#guard (Accelerate.expand [(0,.wake)] 1 4).isNone
#guard (Accelerate.expand [(0,.wake)] 0 1).isNone
#guard (Accelerate.expand [(0,.wake)] 0 (10^80)).isNone

-- Both ports name their argument "units". The second uses the slot
-- immediately after the counted call, regardless of its expansion.
private def policy (why : String) : Program :=
  let event := Expr.var "event_units"
  let next : Core.Template := ⟨"S",[("x",.add (.field "state_x") (.literal 1))]⟩
  let finish := Expr.conj (.op (.cmp .eq) x (.num 20)) (.op (.cmp .eq) event (.num 93))
  { name := "count"
    events := [("Tick",[("units","U")]),("Claim",[("units","U")])]
    routes := [⟨"S","Tick",.op (.cmp .eq) event (.num 2),.direct 1 (.commit next []),true,false,[]⟩,
               ⟨"S","Claim",finish,.direct 2 (.reject why),true,false,[]⟩] }

private def correct (name : String) (n : Int) : Nat × Ordinary.Event → Bool
  | (5,.event e) => e == ⟨name,[("units",.num n)]⟩
  | _ => false

private def stackChecks (root : Paths.Node) (c : Preimage.Change) : IO Unit := do
  let base := policy "A"
  let timed := {base with timers := [("S",5)]}
  let rev := {timed with routes := timed.routes.map fun r => {r with reversible := true}}
  let seeds a b := Accelerate.seeds a b c root 8 10
  unless (seeds timed rev).isEmpty && (seeds timed base).isEmpty &&
      (Accelerate.seeds rev rev c {root with age := 6} 8 10).isEmpty do
    throw <| IO.userError "Incompatible timers, overdue inputs or undo flags entered a run"
  let some (_,p) := (seeds rev rev)[0]? | throw <| IO.userError "Missing reversible run"
  let values n := (History.slot 0 "units",2) :: size n
  unless p.condition.holds (values 20) && p.condition.holds (values 64) &&
      !p.condition.holds (values 65) && !p.condition.holds (values 6) do
    throw <| IO.userError "Wrong reversible count interval"
  -- Seven suffix slots can pop seven records. Inspect the result of
  -- every such undo, including the oldest exposed frame.
  for start in [p.left,p.right] do
    let mut frame := start
    for i in [:8] do
      let record := frame.current.evaluate (values 20)
      unless record == ⟨"S",[("x",.num (20 - (i : Int)))]⟩ && frame.stack.length == 7-i do
        throw <| IO.userError "Incorrect prior frame"
      frame := undo frame

-- Each run has its own payload slot. The second guard reads the end
-- of the first and must also hold strictly between its endpoints.
private def paired (why : String) (gap : Int) : Program :=
  let event := Expr.var "event_units"
  let units n := Expr.op (.cmp .eq) event (.num n)
  let add n : Core.Template := ⟨"S",[("x",.add (.field "state_x") (.literal n))]⟩
  let first := Expr.conj (units 2) (.op (.cmp .lt) x (.num 20))
  let second := Expr.conj (units 7)
    (Expr.conj (.op (.cmp .ge) x (.num 20)) (.op (.cmp .ne) x (.num gap)))
  let finish := Expr.conj (units 93) (.op (.cmp .eq) x (.num 60))
  { name := "pair"
    events := ["Tick","Next","Claim"].map fun name => (name,[("units","U")])
    routes := [⟨"S","Tick",first,.direct 1 (.commit (add 1) []),true,false,[]⟩,
               ⟨"S","Next",second,.direct 2 (.commit (add 2) []),true,false,[]⟩,
               ⟨"S","Claim",finish,.direct 3 (.reject why),true,false,[]⟩] }

private def checkPair (root : Paths.Node) (c : Preimage.Change) : IO Unit := do
  let verify := fun (_ : String) (w : Distinguish.Word) =>
    if w.length == 41 && (w.take 20).all (correct "Tick" 2) &&
        ((w.drop 20).take 20).all (correct "Next" 7) && (w.drop 40).all (correct "Claim" 93)
    then Except.ok Lean.Json.null else Except.error Timing.Failure.replay
  let search gap ask := CLI.Counterexample.search (paired "A" gap) (paired "B" gap) c
    #[root] 1 verify ask
  let ok ← search 41 solveHistory
  let hole ← search 40 solveHistory
  let missing ← search 41 fun qs => do
    if qs.any (·.formula.names.contains "loop_next_count") then return #[]
    solveHistory qs
  unless ok.found.isSome && ok.repeated == 20 && ok.secondRun == 20 && ok.expanded == 41 &&
      hole.found.isNone && hole.attempts == 0 && !hole.failed && missing.failed &&
      missing.attempts == 0 && [ok,hole,missing].all (fun t =>
        t.pairQueries > 0 && t.pairQueries ≤ 32 && t.pairQueries ≤ t.loopQueries &&
        t.loopQueries ≤ t.queries && t.queries ≤ 512) do
    throw <| IO.userError "Two runs lost a payload, a guard or a search limit"

def main : IO Unit := do
  let s : Ordinary.State := ⟨⟨"S",[("x",.num 0)]⟩,[]⟩
  let root : Paths.Node := ⟨"case",s,s,5,[],.yes⟩
  let c := Preimage.Change.templates (fun tag => ⟨tag,[("x",x)]⟩)
  stackChecks root c
  checkPair root c
  let search verify ask := CLI.Counterexample.search (policy "A") (policy "B") c #[root] 1 verify ask
  let accept := fun (_ : String) (word : Distinguish.Word) =>
    if word.length == 21 && (word.take 20).all (correct "Tick" 2) &&
        (word.drop 20).all (correct "Claim" 93) then Except.ok Lean.Json.null else Except.error Timing.Failure.replay
  let answer ← search accept solveHistory
  let decline ← search (fun _ _ => .error .replay) solveHistory
  let forged ← search accept fun qs => do
    if qs.any (fun q => q.formula.names.contains "loop_count") then
      return qs.map fun q => ⟨q,true,size (10^80)⟩
    solveHistory qs
  let missing ← search accept fun qs => do
    if qs.any (fun q => q.label == "migration count") then return #[]
    solveHistory qs
  unless answer.found.isSome && answer.repeated == 20 && answer.expanded == 21 &&
      decline.found.isNone && decline.attempts == 1 && decline.declined == 1 && !decline.failed &&
      [forged,missing].all (fun t => t.failed && t.loopQueries > 0 && t.attempts == 0 &&
        t.declined == 0 && t.found.isNone) do
    throw <| IO.userError "Count, payload slots, solver validation or replay failed"
  IO.println "Counted translations, interval cuts, slot preservation and invalid proposals passed."
