import Fox.Flow

/- Differential tests against both sampled and raw scheduler graphs. -/
open Fox Fox.Flow Fox.Flow.Zone

namespace ClockZones

def bind (srcs : List String) : IO (Flow.Model × Claims) := do
  let (m,claims) ← IO.ofExcept (srcs.mapM Parser.parse >>= bindTrees)
  return (m,claims)

def triage (time := "5min") : IO (Flow.Model × Claims) := do
  let flow ← IO.FS.readFile "docs/examples/reviews.fox"
  let triple := flow.replace "}" "
    check possible(A.WaitingForHuman and B.WaitingForAI)
    check possible(B.WaitingForHuman and A.WaitingForAI)
    check EF(deadlock)
    check AG(not deadlock or AX(deadlock))
    check AF(finished) }"
  let support ← IO.FS.readFile "docs/examples/support.fox"
  let (m,claims) ← bind [triple,support.replace "5min" time]
  return (m,claims.filter (·.1 == 1))

def worker (name : String) (ms : Nat) (retry : Bool) :=
  "module " ++ name ++ " key K source S = Begin | Touch | Cancel | Pause
    process P by K {
      state Running | Paused | Expired | Done
      start S.Begin -> Running
      in Running {
        on S.Touch -> Running
        on S.Pause -> Paused
        on S.Cancel -> Done
        after " ++ toString ms ++ "ms -> " ++ (if retry then "Paused" else "Expired") ++ " }
      in Paused { on S.Begin -> Running }
      otherwise reject Bad }"

def pair (a b : Nat) (retry := false) : IO (Flow.Model × Claims) := bind [
  "flow Pair {
    use Left as A finish Expired | Done
    use Right as B finish Expired | Done
    accept A.S.Begin accept B.S.Begin
    accept A.S.Touch accept B.S.Touch
    accept A.S.Pause accept B.S.Pause
    accept A.S.Cancel accept B.S.Cancel
    check EF(finished) check AF(finished)
    check AG(EF(finished)) check AG(not deadlock)
    check EU(not finished,finished) check AU(not finished,finished)
    check AX(not finished) check EX(finished) check EG(not finished)
    check AG(not (A.Running and B.Running) or EX(A.Expired))
    check EF(A.Running and B.Running and EX(A.Expired)) }",
  worker "Left" a retry,worker "Right" b retry]

-- Reference scheduler for small deadlines. Sample every millisecond up
-- to the last expiry plus one extra tick. An existing backlog locks time.
def exhaustive (m : Flow.Model) (p : Population) : IO (List Population) := do
  let mut out := []
  let lock := Host.lock m p
  for c in p, i in [:p.size] do
    if lock.isSome && lock != some i then continue
    let count := if lock.isSome then 1 else Clock.horizon (deadlines m c) + 2
    if count > 16 then throw <| IO.userError "use short timers for exhaustive tests"
    for dt in [:count] do
      let cur := Host.advance m c dt
      let events := match firstDue m cur with
        | none => offered m c ++ m.accepts.flatMap fun ep =>
          (Payload.rows (fixedKeys m) (liveKeys c) [] (Host.schema m ep)).map (Host.message m ep)
        | some alias => [(alias,Record.mk "after" [])]
      for e in events do
        let result ← IO.ofExcept (batch m p i cur e)
        let reference ← IO.ofExcept (deliverBatch m p i cur e)
        unless result == reference do
          throw <| IO.userError s!"clock reset changed a batch at {populationView p}"
        if let some b := reference then out := b.population :: out
  return out.eraseDups

-- Compare at every reachable state, including nested path formulas.
-- Use both the raw elapsed-time oracle and the host's reduced offsets.
def compareGraph (s : System) (answers : List (Assertion × Sets)) (sampled : Bool)
    (plan : Zone.Plan := none) : IO Nat := do
  let m := s.model
  let mut seen := #[initial m s.count]
  let mut index := 0
  let mut rows := #[]
  while index < seen.size do
    let p := seen[index]!
    let mut next := []
    if sampled then
      for a in Host.available m p do
        if let some b ← IO.ofExcept (batch m p a.index a.sampled a.input) then next := b.population :: next
    else next ← exhaustive m p
    let mut row := []
    for t in next.eraseDups do
      let j := seen.idxOf t
      if j == seen.size then seen := seen.push t
      row := j :: row
    rows := rows.push row
    index := index + 1
  let g := rows.toList
  let read := observe m seen.toList g
  for (a,x) in answers do
    let concrete := CTL.eval g (a.lower g read)
    for p in seen, j in [:seen.size] do
      let representative := match plan with
        | none => p
        | some pins => Orbit.sorted pins p
      unless concrete.contains j == s.contains x representative do
        throw <| IO.userError s!"disagreement at {populationView p} on {repr a}, sampled={sampled}"
  return seen.size

def run (label : String) (data : Flow.Model × Claims) (expected : List Bool)
    (compare := false) : IO (Nat × Nat) := do
  let (m,claims) := data
  let begin ← IO.monoMsNow
  let [count] := sizes claims | throw <| IO.userError "expected one population size"
  let s := system m (← IO.ofExcept (controls m count)) count
  unless s.safe == some true do throw <| IO.userError s!"unsafe batches for {label}"
  let solver := s.solver
  let answers ← claims.mapM fun (_,a) => do
    let some x := solver.eval 64 a | throw <| IO.userError s!"inconclusive: budget for {repr a}"
    return (a,x)
  let got := answers.map fun (_,x) => s.contains x (initial m count)
  unless got == expected do throw <| IO.userError s!"{label} expected {expected}, got {got}"
  unless (solver.eval 0 (.eventually true (.atom (.finished none)))).isNone do
    throw <| IO.userError "exhausted fixed point search returned a verdict"
  unless label.isEmpty do
    IO.println s!"{label}  {s.cs.size} controls, {answers.length} assertions in {(← IO.monoMsNow)-begin}ms"
  if compare then
    return (← compareGraph s answers false, ← compareGraph s answers true)
  return (0,0)

def triageExpected := [true,true,true,true,true,false]

def expected (retry : Bool) :=
  [true,false,true,true,true,false,true,false,true,false,!retry]

-- Compare direct one-step answers at the real five- and ten-minute
-- boundaries. Both timers can expire together. A wins an equal lag.
def boundary : IO Unit := do
  let (m,_) ← pair 300000 600000
  let cs ← IO.ofExcept (controls m)
  let s := system m cs
  let broken := cs.set! 0 {cs[0]! with edges := []}
  if valid m broken || valid m (cs.pop) then throw <| IO.userError "incomplete control table accepted"
  let can := fun role tag => s.solver.eval 1 (.next false (.atom (.state 1 role tag)))
  let some cancel := can "A" "Done" | throw <| IO.userError "missing cancel result"
  let some left := can "A" "Expired" | throw <| IO.userError "missing left result"
  let some right := can "B" "Expired" | throw <| IO.userError "missing right result"
  for a in [299999,300000,300001,300002] do
    for b in [599999,600000,600001,600002] do
      let slots : Case := [("A",{state := ⟨"Running",[]⟩,age := a}),("B",{state := ⟨"Running",[]⟩,age := b})]
      let due := firstDue m slots
      let winner := firstDue m (Host.advance m slots 100)
      unless s.contains cancel #[slots] == due.isNone &&
          s.contains left #[slots] == (winner == some "A") &&
          s.contains right #[slots] == (winner == some "B") do
        throw <| IO.userError s!"incorrect priority at ages {a}, {b}"

def shared (ms : Nat) : IO (Flow.Model × Claims) := bind [
  "flow Shared {
    use Worker as A finish Done
    use Worker as B finish Done
    capacity Desk 2 when A.Running | B.Running
    accept A.S.Begin accept B.S.Begin
    check 2 cases AG(not (A.Running[1] and B.Running[1] and B.Running[2]))
    check 2 cases EF(A.Paused[2] and B.Running[1])
    check 2 cases EF(A.Running[1] and B.Running[1] and EX(A.Paused[1]))
    check 2 cases AG(not deadlock) check 2 cases EF(finished) }",
  worker "Worker" ms true]

-- A starts B in the same batch. A can reset itself via two internal
-- stage changes. B always expires first, so A's eventual handoff can
-- never reach B in Running, even though the control graph includes it.
def handoff (a b : Nat) (closeEarly := false) : IO (Flow.Model × Claims) := bind [
  "flow Handoff {
    use Lead as A finish Done
    use Peer as B finish Done
    link A.Out.Start -> B.S.Start
    link A.Out.Resume -> A.S.Resume
    link A.Out.Close -> B.S.Close
    accept A.S.Begin accept A.S.Reset
    check EF(finished) check AF(finished) check AG(not deadlock)
    check AG(B.Running implies A.Running) }",
  "module Lead key K source S = Begin | Reset | Resume sink Out = Start | Resume | Close
    process P by K {
      state Running | Paused | Done
      start S.Begin -> Running emit Out.Start
      in Running {
        on S.Reset -> Paused emit Out.Resume
        after " ++ toString a ++ "ms -> Done emit Out.Close }
      in Paused { on S.Resume -> Running }
      otherwise reject Bad }",
  "module Peer key K source S = Start | Close
    process P by K {
      state Running | Paused | Done
      start S.Start -> Running
      in Running { " ++ (if closeEarly then "on S.Close -> Done " else "") ++
      "after " ++ toString b ++ "ms -> Paused }
      in Paused { on S.Close -> Done }
      otherwise reject Bad }"]

def histories (file role assertion : String) : IO (Flow.Model × Claims) := do
  let src ← IO.FS.readFile s!"docs/examples/{file}.fox"
  let lib ← IO.FS.readFile s!"docs/examples/{role}.fox"
  let src := (src.splitOn "check").head!
  let src := src.replace "{" "{
    use Worker as A finish Done
    use Worker as B finish Done"
  bind [src ++ " accept A.S.Begin accept B.S.Begin
    check AG(not deadlock) check EF(A.Paused and B.Running and " ++ assertion ++ ") }",
    lib, worker "Worker" 1 true]

def interactions : IO Unit := do
  let results := [true,true,true,true,false]
  discard <| run "shared desk" (← shared 1) results true
  discard <| run "shared desk, 5min" (← shared 300000) results
  let linked ← handoff 2 1
  let cs ← IO.ofExcept (controls linked.1)
  unless cs.any (fun r => !(faults linked.1 r.slots).isEmpty) do
    throw <| IO.userError "expected an unreachable failure"
  discard <| run "linked resets" linked [true,false,true,true] true
  discard <| run "linked resets, 10min" (← handoff 600000 300000) [true,false,true,true]
  -- At a tie A wins. Even if B accepts Close in Running, B is overdue.
  for early in [false,true] do
    let (bad,_) ← handoff 1 1 early
    let failed := system bad (← IO.ofExcept (controls bad))
    unless failed.safe == some false do throw <| IO.userError "accepted a failed internal handoff"
    if early then
      let c : Case := [("A",{state := ⟨"Running",[]⟩}),("B",{state := ⟨"Running",[]⟩})]
      let sample := Host.advance bad c 2
      let event := ("A",Record.mk "after" [])
      for result in [batch bad #[c] 0 sample event,deliverBatch bad #[c] 0 sample event] do
        unless result matches .error _ do throw <| IO.userError "delivered to overdue B"
  -- A fifth participant no longer disables the clock checker.
  let five ← bind ["flow Five {
    use Watch as A finish Done use Watch as B finish Done use Watch as C finish Done
    use Watch as D finish Done use Watch as E finish Done
    capacity Desk 1 when A.Running | B.Running | C.Running | D.Running | E.Running
    accept A.S.Begin accept B.S.Begin accept C.S.Begin accept D.S.Begin accept E.S.Begin
    check EF(E.Running) check AG(not (A.Running and E.Running)) }",
    worker "Watch" 300000 true]
  discard <| run "five timers" five [true,true]
  let (m,_) ← shared 1
  for broken in [{m with avoid := [[("A","Paused")]]},
      {m with capacities := [("Desk",(1,[("A","Paused"),("B","Paused")]))]}] do
    let s := system broken (← IO.ofExcept (controls broken))
    unless s.safe == some false do throw <| IO.userError "ignored a failed expiry"
  discard <| run "journal edits" (← histories "recount" "printing" "Run.Done") [true,true] true
  discard <| run "undo" (← histories "reservations" "budget" "Plan.Published") [true,true] true

-- Compare both solvers from fresh, then compare the joint answer to
-- the raw scheduler at every reachable population.
def composition : IO Unit := do
  let (m,checks) ← shared 1
  let free := {m with capacities := []}
  let localTable ← IO.ofExcept (controls free)
  let solo := system free localTable
  let joint := system free (← IO.ofExcept (controls free 2)) 2
  let start := initial free 2
  let running := Assertion.atom (.state 2 "A" "Running")
  let done := Assertion.atom (.finished (some 1))
  let formulas := checks.map Prod.snd ++ [
    .next false running, .next true running, .next true (.neg done),
    .eventually true done, .untilOp false (.neg done) running,
    .always false (.neg done), .always true (.implies running (.next false running))]
  let mut answers := []
  for a in formulas do
    let some x := joint.solver.eval 64 a | throw <| IO.userError "joint fixed point"
    let got := Zone.answer solo 2 a
    unless got == some (joint.contains x start) do
      throw <| IO.userError s!"case composition disagreed for {repr a} with {got}"
    answers := (a,x) :: answers
  let count ← compareGraph joint answers false
  -- A forced expiry in case 1 blocks case 2. Two backlogs cannot
  -- occur together, even though each can occur in isolation.
  let slots : Case := [("A",{state := ⟨"Running",[]⟩,age := 2}),("B",{})]
  -- On a tie, A expires first and B must expire on the very next turn.
  let pending := fun (i : Nat) => Assertion.meet (.atom (.state i "B" "Running"))
    (.next true (.atom (.state i "B" "Paused")))
  let one := Assertion.eventually false (pending 1)
  let both := Assertion.eventually false (.meet (pending 1) (pending 2))
  for (a,want) in [(one,true),(both,false)] do
    unless Zone.answer solo 2 a == some want && Zone.evaluate joint a == some want do
      throw <| IO.userError s!"ignored a pending expiry for {repr a}"
  let some canStart := (Independent.solver solo 2).eval 64 (.next false running)
    | throw <| IO.userError "missing next step"
  if Independent.contains solo canStart (start.set! 0 slots) then
    throw <| IO.userError "allowed case 2 to bypass a backlog"
  IO.println s!"Independent cases, {count} concrete populations and {formulas.length} assertions"

-- Computation must also work in the kernel for nonempty payloads.
private def ticket (n : Int) : Case := [("Desk",{state := ⟨"Wait",[("ticket",.num n)]⟩})]

example : orderFor (some [1]) #[ticket 2,ticket 3,ticket 1] = #[2,1,0] := by decide +kernel

def symmetry : IO Unit := do
  let (base,_) ← handoff 2 1
  let m := {base with capacities := [("Desk",(2,[("A","Running")]))]}
  let busy := Assertion.atom (.state 2 "A" "Running")
  let done := Assertion.atom (.finished (some 2))
  let allDone := Assertion.atom (.finished none)
  let nested := Assertion.always true (.implies busy (.eventually false done))
  let formulas : List Assertion := [nested,.next true (.neg done),.next false busy,
    .eventually false allDone,.eventually true allDone,.always false (.neg busy),
    .untilOp false (.neg done) busy,.untilOp true (.neg done) busy,.atom .deadlock]
  let plan := Zone.symmetry [(3,nested),(4,.atom (.finished (some 1)))] 3
  unless plan == some [1] && (Zone.symmetry [(3,nested),(3,.atom (.finished (some 1)))] 3).isNone do
    throw <| IO.userError "wrong fixed indices for nested assertions or mixed population sizes"
  let rows ← IO.ofExcept (controls m 3 plan)
  let all ← IO.ofExcept (controls m 3)
  unless rows.size < all.size do throw <| IO.userError "no case permutations eliminated"
  let s := system m rows 3
  unless s.safe == some true do throw <| IO.userError "spurious failure after reordering"
  let answers ← formulas.mapM fun a => do
    let some sets := s.solver.eval 64 a | throw <| IO.userError "reduced fixed point exhausted"
    unless Zone.evaluate s a == some (s.contains sets (initial m 3)) do
      throw <| IO.userError s!"early search disagreed with full fixed point for {repr a}"
    return (a,sets)
  let canBegin := s.solver.atom (.state 2 "A" "Running")
  unless (seek s canBegin 1).isNone && seek s canBegin 2 == some true do
    throw <| IO.userError "early search must distinguish exhaustion from a witness"
  let count ← compareGraph s answers false plan
  let some i := rows.findIdx? (fun row => row.edges.any (·.order != #[0,1,2]))
    | throw <| IO.userError "expected reordered clocks"
  let altered := rows.set! i {rows[i]! with edges := rows[i]!.edges.map fun e => {e with order := #[0,1,2]}}
  if valid m altered 3 plan || valid m rows 3 (some [0]) then
    throw <| IO.userError "accepted changed clock mapping or fixed index"
  let (broken,_) ← handoff 1 1
  let bad := {broken with capacities := m.capacities}
  let unsafeTable ← IO.ofExcept (controls bad 3 plan)
  unless (system bad unsafeTable 3).safe == some false do
    throw <| IO.userError "symmetry hid a failed linked expiry"
  IO.println s!"Symmetry, {count} concrete populations matched {rows.size} representative rows"

def progress : IO Unit := do
  let flow ← IO.FS.readFile "docs/examples/dispatch/flow.fox"
  let body := (flow.splitOn "  check").head!
  let complete ← Flow.analyze "docs/examples/dispatch" (body ++ "
    check 1000000 cases AG(not deadlock)
    check 1000000 cases AG(EF(finished))
    check 1000000 cases AG(Pack.Waiting[1000000] implies EF(Pack.Ready[1000000]))
    check 1000000 cases AF(finished)
    check 1000000 cases AF(Pack.Ready[1000000])
    check 1000000 cases AU(not Pack.Ready[1000000], Pack.Ready[1000000]) }")
  unless complete.graphs.map (fun g => (g.size,g.nodes.size)) == [(2,8),(3,20)] do
    throw <| IO.userError "unexpected progress search"
  -- Packing is inevitable, but the parcel must wait before it is ready.
  let early := body ++ "
    check 1000000 cases AU(not Pack.Waiting[1000000], Pack.Ready[1000000]) }"
  let violated ← IO.ofExcept (Flow.reconstruct early complete.files)
  if CTL.check violated.data then throw <| IO.userError "strong until missed the waiting stage"
  let job := "module Worker key Job source Desk = Enter | Loop | End
    process Task by Job { state Busy | Done start Desk.Enter -> Busy
      in Busy { on Desk.Loop -> Busy on Desk.End -> Done } otherwise reject Bad }"
  let source := "flow Work { use Worker as A finish Done "
  let check := fun s => do
    let v ← IO.ofExcept (Flow.reconstruct (source ++ s ++ " }") [job])
    pure (CTL.check v.data)
  -- The only infinite run can use an unnamed actor. Its self-loop
  -- must survive projection even though the actor's record is unchanged.
  let cycle := "accept A.Desk.Enter accept A.Desk.Loop accept A.Desk.End check 1000000 cases "
  for (formula,expected) in [("EG(not A.Busy[1000000])",true),("AF(A.Busy[1000000])",false),
      ("AF(finished)",false),("AG(EF(finished))",true),("AU(not finished[1000000],A.Busy[1000000])",false),
      ("AU(A.Busy[1000000],finished[1000000])",false)] do
    unless (← check (cycle ++ formula)) == expected do
      throw <| IO.userError s!"missed starvation or guard violation for {formula}"
  let desk := "capacity Desk 1 when A.Busy accept A.Desk.Enter check 1000000 cases "
  for (formula,expected) in [("possible(deadlock)",true),("AG(not deadlock)",false),
      ("AF(A.Busy[1000000])",false),("EG(not finished)",true),("AG(EF(finished))",false)] do
    unless (← check (desk ++ formula)) == expected do
      throw <| IO.userError s!"missed the stuck resource holder in {formula}"
  -- Two nested next operators need the declared width. A single
  -- terminal row fits easily, even with more than 64 live cases.
  unless ← check "accept A.Desk.End check 128 cases AX(AX(deadlock))" do
    throw <| IO.userError "a wide terminal graph was rejected"
  let .error msg := Flow.reconstruct (source ++ "accept A.Desk.End check 1000000 cases AX(AX(deadlock)) }") [job]
    | throw <| IO.userError "oversize graph allocated"
  unless msg.contains "inconclusive: population budget" do throw <| IO.userError msg
  IO.println "Shared completion, blocked jobs, starvation and wide graphs OK"

def scale : IO Unit := do
  let src ← IO.FS.readFile "docs/examples/reviews.fox"
  -- Multiple conjunctions exercise repeated lookups in the same column.
  let larger := ((src.replace "2 cases" "1000000 cases").replace "B.WaitingForAI[2]"
    "B.WaitingForAI[1000000] and C.WaitingForHuman[1000000] and A.WaitingForAI[1000000]").replace "}" "
    check 1000000 cases possible(deadlock)
    check 1000000 cases always(not finished) }"
  let v ← Flow.analyze "docs/examples" larger
  let some [(1,cs)] := v.zones | throw <| IO.userError "expected one shared control table"
  unless Independent.blocked v.model do
    throw <| IO.userError "missing the three timeouts that leave all reviews waiting"
  -- Expiry finishes all three jobs. Pausing before expiry leaves one stuck.
  -- The short run misses this path, so the zone search must still run.
  let (pause,_) ← bind [
    "flow Pause { use Job as A finish Expired | Done
      use Job as B finish Expired | Done use Job as C finish Expired | Done
      accept A.S.Begin accept B.S.Begin accept C.S.Begin accept A.S.Pause
      check possible(deadlock) }",
    (worker "Job" 300000 false).replace "on S.Begin -> Running" "on S.Cancel -> Done"]
  let rows ← IO.ofExcept (controls pause)
  if Independent.blocked pause ||
      Zone.answer (system pause rows) 1 (.eventually false (.atom .deadlock)) != some true then
    throw <| IO.userError "a missed witness hid a reachable deadlock"
  unless cs.size == 71 && sizes (queries v.model v.checks) == [1,2] && Zone.answer (system v.model cs) 2
      (.eventually false (.atom (.finished none))) == some false do
    throw <| IO.userError "lost the unreachable completion result"
  let flow ← IO.FS.readFile "docs/examples/dispatch/flow.fox"
  let bench := (flow.splitOn "  check").head! ++ "
    check 1000000 cases possible(Pack.Waiting[1000000])
    check 1000000 cases possible(finished) }"
  for c in [6,64] do
    let d ← Flow.analyze "docs/examples/dispatch" (bench.replace "Bench 1" s!"Bench {c}")
    unless d.graphs.map (fun g => (g.size,g.nodes.size)) == [(1,3)] do
      throw <| IO.userError "an untimed resource inflated the population"
  let noBench := bench.replace "capacity Bench 1 when Pack.Waiting" ""
  let mixed := noBench.replace "}" "
    check 1000000 cases AG(Pack.Waiting[1000000] implies EF(Pack.Ready[1000000])) }"
  let independent ← Flow.analyze "docs/examples/dispatch" mixed
  unless sizes (queries independent.model independent.checks) == [1] do
    throw <| IO.userError "independent case blocked an unrelated path"
  let opposite := mixed.replace "EF(Pack.Ready[1000000])"
    "EF(not Pack.Waiting[1000000] and not Pack.Ready[1000000])"
  let rejected ← IO.ofExcept (Flow.reconstruct opposite independent.files)
  if CTL.check rejected.data then throw <| IO.userError "lost a nested counterexample"
  -- Case 3 can act before either of the first two. Retaining only
  -- the named cases would turn this failed AX into a false success.
  let ax := (flow.splitOn "  check").head! ++ "
    check 1000000 cases AX(Pack.Waiting[1] or Pack.Waiting[2]) }"
  let parsed ← IO.ofExcept (Flow.reconstruct ax independent.files)
  unless sizes (queries parsed.model parsed.checks) == [3] && !(CTL.check parsed.data) do
    throw <| IO.userError "omitted unnamed first mover"
  IO.println s!"1,000,000 independent cases reused {cs.size} states, untimed benches used 3"

-- Exercise both host APIs on the same tied expiries. After processing
-- A, only B can act, in the same case and without advancing the clock.
def indexed : IO Unit := do
  let (m,_) ← pair 5 5 true
  let step (s : Host.Runtime m) (i dt : Nat) (alias tag : String) := do
    let choices := s.availableAt i dt
    unless choices == Host.availableAt m s.population i dt do
      throw <| IO.userError "indexed clock differs"
    let some a := choices.find? fun a => a.input.1 == alias && a.input.2.tag == tag
      | throw <| IO.userError s!"missing action {alias}.{tag}"
    let some b ← IO.ofExcept (s.dispatch a) | throw <| IO.userError "unexpected refusal"
    unless (← IO.ofExcept (Host.dispatch m s.population a)) == some b.batch do
      throw <| IO.userError "indexed batch differs"
    return b.state
  let a ← step (Host.Runtime.start m 4) 2 0 "A" "S.Begin"
  let both ← step a 2 0 "B" "S.Begin"
  let due ← step both 2 6 "A" "after"
  unless due.nextDue == some 2 && (due.availableAt 1 0).isEmpty && (due.availableAt 2 1).isEmpty do
    throw <| IO.userError "lost expiry priority"
  let ready ← step due 2 0 "B" "after"
  unless ready.nextDue.isNone do throw <| IO.userError "stale pending expiry"

-- Exercise dispatch on the original population. Enumerating all delays
-- here would expose 300,001 different ages of the active request.
def handoffAtScale (m : Flow.Model) : IO Unit := do
  let rt := Host.Runtime.start m 1000000
  let p := rt.population
  let choose (pop : Population) (i dt : Nat) (role tag : String) := do
    let some a := (Host.availableAt m pop i dt).find? fun a =>
      a.input.1 == role && a.input.2.tag == tag
      | throw <| IO.userError s!"missing {role}.{tag} at {dt} ms"
    return a
  let takeStep (pop : Population) (a : Host.Attempt) := do
    let some b ← IO.ofExcept (Host.dispatch m pop a) | throw <| IO.userError "unexpected refusal"
    return b.population
  let ask ← choose p 999999 0 "A" "Customer.Ask"
  let some x ← IO.ofExcept (rt.dispatch ask) | throw <| IO.userError "indexed request refused"
  let active ← takeStep p ask
  let other ← choose active 1 0 "B" "Customer.Ask"
  unless (← IO.ofExcept (Host.dispatch m active other)).isNone &&
      (← IO.ofExcept (x.state.dispatch other)).isNone do
    throw <| IO.userError "admitted a second request"
  let expiry ← choose active 999999 300001 "A" "after"
  let early := Host.atDelay m active[999999]! 300000
  for bad in [{expiry with index := p.size},{expiry with sampled := early},
      {expiry with sampled := []},{other with sampled := expiry.sampled}] do
    if let .ok _ := Host.dispatch m active bad then throw <| IO.userError "accepted a forged attempt"
    if let .ok _ := x.state.dispatch bad then throw <| IO.userError "indexed host accepted a forged attempt"
  let some y ← IO.ofExcept (x.state.dispatch expiry) | throw <| IO.userError "indexed expiry refused"
  let some z ← IO.ofExcept (y.state.dispatch other) | throw <| IO.userError "stale counter"
  let queued ← takeStep active expiry
  let final ← takeStep queued other
  unless z.state.population == final && final.size == 1000000 && reads m final false (.state 1000000 "A" "Queued") &&
      reads m final false (.state 2 "B" "Trying") do
    throw <| IO.userError "handoff changed the case indices"

-- Compare the same checks before and after projection. Every assertion
-- has its own support, even when they share the same control table.
def cutoffs : IO Unit := do
  let src ← IO.FS.readFile "docs/examples/shared.fox"
  let retry ← IO.FS.readFile "docs/examples/retry.fox"
  let large := ((src.replace "2 cases" "1000000 cases").replace "[1]" "[1000000]").replace "}" "
    check 1000000 cases possible(A.Queued[3] and B.Trying[99])
    check 1000000 cases always(A.Trying[47] implies not finished[47]) }"
  let u ← Flow.analyze "docs/examples" large
  let m := u.model
  handoffAtScale m
  unless Independent.blocked m 2 do throw <| IO.userError "missed the shared-agent deadlock"
  let some [(2,rows)] := u.zones | throw <| IO.userError "expected a two-case cutoff"
  let small := queries m u.checks
  unless sizes u.checks == [1000000] && sizes small == [2] && rows.size == 48 &&
      Zone.check m [(2,rows)] small && !(valid m rows.pop 2 (Zone.symmetry small 2)) do
    throw <| IO.userError "incorrect scope, incomplete table or invalid reduced assertions"
  let full := system m (← IO.ofExcept (controls m 4)) 4
  let reduced := system m (← IO.ofExcept (controls m 4 (some [0,1]))) 4
  unless full.cs.size == 1280 && reduced.cs.size == 736 do throw <| IO.userError "unexpected reduction"
  let pair := system m rows 2
  for (_,a) in small do
    unless Zone.evaluate reduced a == some true do throw <| IO.userError "symmetry changed a claim"
  let busy := Assertion.atom (.state 4 "A" "Trying")
  let other := Assertion.atom (.state 2 "B" "Trying")
  let done := Assertion.atom (.finished (some 4))
  for a in [Assertion.always true (.neg (.meet busy other)),.eventually false (.meet busy other),
      .eventually false (.join done busy),.always true (.implies busy done),
      .eventually false (.meet busy (.neg busy)),.eventually false (.atom (.finished none)),
      .meet (.eventually false busy) (.eventually false other),
      .eventually false (.meet busy (.eventually false other)),
      .always true (.implies busy (.always true (.neg done))),
      .untilOp false (.neg busy) other,.untilOp false busy other,
      .next false busy,.next true busy,.next false (.eventually false busy)] do
    let (k,b) := Cutoff.reduce m (4,a)
    let some answer := Zone.evaluate full a | throw <| IO.userError "missing full result"
    unless k == 2 && Zone.evaluate pair b == some answer do
      throw <| IO.userError s!"projection changed {repr a}"
  let three := system m (← IO.ofExcept (controls m 3)) 3
  let allDone := Assertion.atom (.finished none)
  for a in [Assertion.always true (.neg (.atom .deadlock)),.eventually false (.atom .deadlock),
      .always true (.eventually false allDone),.always true (.eventually false other),
      .always true (.implies busy (.eventually false (.atom (.state 4 "A" "Queued")))),
      .eventually true allDone,.always false (.neg allDone),.eventually true done,
      .always false busy,.untilOp true busy done,.always true (.eventually false busy)] do
    let (k,b) := Cutoff.reduce m (4,a)
    let some answer := Zone.evaluate full a | throw <| IO.userError s!"missing full result for {repr a}"
    let system' := if k == 2 then pair else three
    unless k == system'.count && Zone.evaluate system' b == some answer do
      throw <| IO.userError s!"progress changed {repr a}"
  for a in [Assertion.always true (.next true busy),.next false (.next false busy),
      .untilOp true busy (.next false other),.eventually true (.always true done),.always false (.atom .deadlock)] do
    unless Cutoff.reduce m (1000000,a) == (1000000,a) do throw <| IO.userError "unsafe cutoff"
  let triple := Assertion.eventually false (.meet busy (.meet other (.atom (.state 1 "A" "Queued"))))
  let occupied := {m with capacities := [("Desk",(1,[("A","fresh")]))]}
  unless (Cutoff.reduce m (1000000,triple)).1 == 3 && (Cutoff.reduce occupied (1000000,triple)).1 == 1000000 do
    throw <| IO.userError "lost a case or discarded initial demand"
  -- A retry in one case can fail only when two other cases hold the agent.
  let blocked := "flow Block {
    use Support.Retry as A finish ReplyRequested | Withdrawn
    capacity Agent 2 when A.Trying
    offer A.Customer.Ask(ticket = \"a\")
    offer A.Agent.Failed(ticket = \"a\", attempt = 1)
    check 1000000 cases possible(A.Queued[1000000]) }"
  discard <| IO.ofExcept (Flow.reconstruct (blocked.replace "1000000" "2") [retry])
  let .error msg := Flow.reconstruct blocked [retry] | throw <| IO.userError "missed blocked retry"
  unless msg.contains "capacity blocks expiry" && msg.contains "3 representative slots" do
    throw <| IO.userError s!"unexpected failure {msg}"
  IO.println s!"1,000,000 shared cases checked with {rows.size} control states"

-- Exercise the certificate path on a small cyclic model. Keeping the
-- bounds large ensures a graph-only implementation cannot pass this test.
def certificate : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "worker.fox") "module Worker key Job type Count = Int[1..3]
    source Desk = Begin(n: Count)
    process Task by Job {
      state Waiting | Paused | Done
      start Desk.Begin(n) -> Waiting
      in Waiting { after 5min -> Paused }
      in Paused { on Desk.Begin(n) -> Waiting }
      otherwise reject Bad }"
  let src := "flow Restart {
    use Worker as A finish Done
    use Worker as B finish Done
    capacity Desk 1 when A.Waiting | B.Waiting
    accept A.Desk.Begin accept B.Desk.Begin
    check EF(A.Paused and B.Waiting)
    check EG(not finished)
    check 2 cases EF(A.Paused[2] and B.Waiting[1]) }"
  let file := dir / "Restart-Flow.lean"
  let large := (src.replace "2 cases" "10000 cases").replace "[2]" "[10000]"
  for flow in [large,src.replace "EF(A.Paused[2] and B.Waiting[1])" "AG(not deadlock)"] do
    let v ← Flow.analyze dir flow
    unless v.zones.isSome do throw <| IO.userError "missing clock proof"
    IO.FS.writeFile file v.certificate
    kernelCheck file

end ClockZones
open ClockZones

def clockZoneTests : IO Unit := do
  boundary
  interactions
  composition
  symmetry
  progress
  scale
  indexed
  cutoffs
  certificate
  discard <| run "5min x 3" (← triage) triageExpected
  for retry in [false,true] do
    discard <| run s!"5min + 10min, retry={retry}" (← pair 300000 600000 retry) (expected retry)
  let mut raw := 0
  let mut reduced := 0
  for a in [1:5] do
    for b in [1:5] do
      for retry in [false,true] do
        let (x,y) ← run "" (← pair a b retry) (expected retry) true
        raw := raw + x
        reduced := reduced + y
  IO.println s!"32 pairs, {raw} raw and {reduced} sampled states matched"
  let (x,y) ← run "1ms x 3" (← triage "1ms") triageExpected true
  IO.println s!"Three timers, {x} raw and {y} sampled states matched"

def main : IO Unit := clockZoneTests
