import Fox.CLI.History
import Fox.Application.Elapsed
import Fox.Migration.LiveStages
import Fox.Migration.Partition

open Fox Fox.Migration Fox.Equivalence

private def limit := Expr.num 10000
private def used := Expr.var "state_used"
private def units := Expr.var "event_units"
private def remaining := Expr.op .sub limit used
-- A true equality can move a term across an output expression.
-- The very same atom on the other side of a branch cannot.
private def unusedBudget := Expr.op (.cmp .eq) used (.num 0)
#guard Outputs.value [(unusedBudget,true)] remaining limit
#guard !Outputs.value [(unusedBudget,false)] remaining limit
private def room := Expr.op (.cmp .le) (.op .add used units) limit
private def fits := Expr.op (.cmp .le) units remaining

#guard Aligned.equal room fits
#guard Aligned.equal room (.op (.cmp .ge) remaining units)
#guard Aligned.equal room (.op (.cmp .lt) units (.op .add remaining (.num 1)))
#guard Aligned.equal (.op (.cmp .gt) units (.num (-1))) (.op (.cmp .le) (.num 0) units)
#guard Aligned.equal (.op (.cmp .eq) used units) (.op (.cmp .eq) units used)
#guard Aligned.equal (.op (.cmp .ne) used units) (.op (.cmp .ne) units used)
#guard !Aligned.equal (.op (.cmp .eq) used units) (.op (.cmp .ne) units used)
#guard !Aligned.equal room (.op (.cmp .lt) units remaining)
#guard !Aligned.equal room (.op (.cmp .le) remaining units)
#guard !Aligned.equal room (.op (.cmp .le) units (.op .sub (.num 10001) used))
#guard Symbolic.compareArms [(room,.reject "same")] [(fits,.reject "same")]
#guard !Symbolic.compareArms [(room,.reject "same")] [(fits,.reject "different")]
#guard !Symbolic.compareArms [(room,.reject "same")] [(fits,.reject "same"),(fits,.reject "same")]

private def budget : Record := ⟨"Draft",[("used",used)]⟩
private def proposal : Coordinates.Templates := fun _ => ⟨"Draft",[("available",remaining)]⟩
private def inverse (n : Int) : Coordinates.Templates :=
  fun _ => ⟨"Draft",[("used",.op .sub (.num n) (.var "state_available"))]⟩

#guard Coordinates.reversible proposal (inverse 10000) budget
#guard !Coordinates.reversible proposal (inverse 9999) budget
-- An absent state field must not fall through to a coincidentally named
-- value in the old record. An event field is visible only to the route.
#guard (Coordinates.read ⟨"Empty",[]⟩ true used).val [("state_used",17)] == 0
#guard (Coordinates.read ⟨"Empty",[]⟩ true units).val [("event_units",17)] == 17
#guard (Coordinates.read ⟨"Empty",[]⟩ false units).val [("event_units",17)] == 0

-- Agreement covers arbitrary lists, including undo between timed events.
example {m n rows} (ok : Representation.check m n rows)
    (s : Ordinary.State) (xs : List (Nat × {_e : Ordinary.Event // True})) :
    let f := Coordinates.apply (Representation.forward rows)
    run (FrameMap.restricted n.runtime (fun _ => True)) (Simulation.frame f s) xs =
      (run (FrameMap.restricted m.runtime (fun _ => True)) s xs).map fun (os,t) =>
        (os.map (FrameMap.reply f),Simulation.frame f t) :=
  FrameMap.continuation (FrameMap.structural (Representation.agrees ok) s) xs

-- Proposed live stages must contain every undo frame, even when the
-- current tag alone is terminal. A false restriction cannot justify a root.
private def closedCase : Ordinary.State := ⟨{tag := "Published"},[]⟩
private def undoCase : Ordinary.State := {closedCase with stack := [{tag := "Draft"}]}
#guard LiveStages.within ["Published"] closedCase
#guard !LiveStages.within ["Published"] undoCase
#guard LiveStages.within ["Draft","Published"] undoCase
#guard !LiveStages.within [] closedCase
#print axioms LiveStages.safe

open Fox.Flow.Zone

private def early : Matrix := [⟨1,0,0⟩,⟨0,1,0⟩]
private def either : Matrix := [⟨1,0,1⟩,⟨0,1,0⟩]
#guard Placement.covered 1 early [either]
#guard !Placement.covered 1 either [early]
#guard Placement.ready (fun x y => x == 1 && y == 2) [2] 1
#guard !Placement.ready (fun x y => x == 1 && y == 2) [1] 2

-- A wake exactly at the boundary retains the old age. One tick later
-- the same order forces expiry and changes the answer and the next age.
private def alarm : Runtime.Machine Bool Bool Unit where
  run _ _ := some (.commit true [()])
  reversible _ _ := false
  sameStage := (· == ·)
  canUndo := false
  delay s := if s then none else some 5
  internal := id
  expiry := some true

private def asleep : Placement.Position Bool := ⟨⟨false,[]⟩,⟨0,4⟩⟩
private def quiet (i : Nat) : Placement.Observation Bool Bool Unit :=
  ⟨.wake,if i == 2 then some 5 else none,fun f answers => !f.current && answers.isEmpty⟩
private def wakes (time : Int) := Placement.Schedules.replay alarm quiet
  (fun i => if i == 2 then time else 0) (some asleep) [1,2]

#guard wakes 1
#guard !wakes 0
#guard !wakes 2

-- A counterexample proposal is untrusted until replayed. A matching
-- clock value alone cannot replace a missing call or reverse a known tie.
private def clocks : Placement.Evidence :=
  .ofLinks [1,2] (fun _ => ⟨0,2⟩) [⟨1,2,0,some 1⟩]
private def verifies (start a b : Nat) (ids : List Nat) (claim : Bool) :=
  let q := Placement.Exhaustion.Problem.mk alarm quiet clocks.pre 2 0
  let w := Placement.Exhaustion.Schedule.mk (fun i => [start,a,b][i]?.getD 0) ids
  (Placement.Exhaustion.certify q asleep clocks w claim).isSome

#guard verifies 0 0 1 [1,2] true
#guard !verifies 0 0 1 [1,2] false
#guard verifies 0 1 1 [1,2] true
#guard !verifies 0 1 1 [2,1] true
#guard !verifies 0 1 1 [1,1] true
#guard !verifies 0 1 1 [2] true
#guard !verifies 1 1 2 [1,2] true
#guard !verifies 0 0 2 [1,2] false
#guard verifies 0 1 2 [1,2] false
#guard !verifies 0 2 3 [1,2] false

#print axioms Placement.Evidence.compile_iff
#print axioms Placement.Evidence.indexed_eq
#print axioms Placement.Evidence.order_iff
#print axioms Placement.negative_empty
#print axioms Placement.Exhaustion.search
#print axioms Placement.Exhaustion.quiet_sound
#print axioms Placement.Exhaustion.simultaneous_sound
#print axioms Placement.Exhaustion.certify
#print axioms Placement.Exhaustion.Verdict.exactly
#print axioms Placement.Exhaustion.Verdict.exactlyElapsed
#print axioms Placement.Exhaustion.Outcomes.independent
#print axioms Placement.Exhaustion.Outcomes.classify_exact
#print axioms CLI.History.indexOf
#print axioms CLI.History.matches_iff
#print axioms CLI.History.classify_calls
#print axioms Placement.Origin.elapsed
#print axioms Placement.Schedules.all_iff
#print axioms Placement.Schedules.samples
#print axioms Placement.Schedules.reuse
#print axioms Aligned.sound
#print axioms Outputs.value_sound
#print axioms Restricted.safe
#print axioms Partition.image_eq
#print axioms Partition.safe
#print axioms FrameMap.checkedPrefix
#print axioms Partition.frontier
#print axioms Partition.roundTrip
#print axioms Guarded.agrees
#print axioms Guarded.sound
#print axioms Guarded.noCollapse
#print axioms Representation.roundTrip
#print axioms Representation.agrees
#print axioms Placement.order_iff
#print axioms Placement.stable
#print axioms Placement.split_iff
#print axioms Placement.covered_sound

-- Cross-check sparse feasibility against direct integral placements,
-- independent of the order search and its observation predicates.
private def smallZones : IO Unit := do
  let values := List.range 4
  let windows := values.flatMap fun hi => (List.range (hi+1)).map fun lo =>
    Placement.Window.mk lo hi
  let within := fun (x : Nat) (w : Placement.Window) => w.low ≤ x && x ≤ w.high
  for a in windows do
    for b in windows do
      for u in windows do
        for v in windows do
          let data : Placement.Evidence :=
            .ofLinks [1,2] (fun i => if i == 1 then a else b)
              [⟨0,1,u.low,some u.high⟩,⟨1,2,v.low,some v.high⟩]
          let possible := values.any fun x => within x a && within x u &&
            values.any fun y => x ≤ y && within y b && within (y-x) v
          match Placement.solve 2 data.compile with
          | .point .. => unless possible do throw <| IO.userError "spurious clock solution"
          | .empty _ => if possible then throw <| IO.userError "lost clock solution"
          | .unknown => throw <| IO.userError "unresolved two-call clock constraints"
  IO.println "10,000 clock problems agree with direct placement."

def main : IO Unit := do
  smallZones
  let .empty _ := Placement.solve 2 [⟨1,2,-1⟩,⟨2,1,0⟩] |
    throw <| IO.userError "inconsistent order was not excluded"
  let .point atMs .. := Placement.solve 2 [⟨0,1,-1⟩,⟨1,2,-300001⟩,⟨2,0,300002⟩] |
    throw <| IO.userError "missing joint clock assignment"
  unless atMs 1 == 1 && atMs 2 == 300002 do throw <| IO.userError "incorrect joint placement"
  IO.println "Record recovery, continuation and joint timing checks passed."
