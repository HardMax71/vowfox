import Fox.Migration.Timing

open Fox Fox.Migration Fox.Equivalence Fox.ClockWindow

#print axioms Timing.limit_iff
#print axioms Timing.allowed_iff
#print axioms Timing.between_iff
#print axioms Timing.deadline_iff
#print axioms Timing.constraints_iff
#print axioms Timing.compile_iff
#print axioms Timing.propose_sound
#print axioms Timing.noSchedule
#print axioms Timing.Evidence.complete
#print axioms Timing.Evidence.sound

private def event (name : String) : Ordinary.Event := .event ⟨name,[]⟩
private def active : Ordinary.State := ⟨⟨"Active",[]⟩,[]⟩

private def policy (deadline : Nat) (why : String) : Ordinary.Model where
  run s e :=
    if e.tag == "Start" then some (.commit active.current [])
    else if e.tag == "Tick" then some (.commit s [])
    else some (.reject why)
  reversible _ _ := false
  sameStage s t := s.tag == t.tag
  canUndo := false
  delay s := if s.tag == "Active" then some deadline else none
  expiry := some ⟨"after",[]⟩

private def fixed (n : Nat) : Range := ⟨n,n,Nat.le_refl _⟩
private def one := fixed 1
private def gap : Range := ⟨1,3,by decide⟩
private def price : Distinguish.Word := [(0,event "Tick"),(0,event "Claim")]

#guard Timing.allowed gap [5000,3,1]
#guard !Timing.allowed gap [0,2,4]
#guard Timing.limit 1 2 512 (some 10) == 9
#guard Timing.limit 1 1 512 (some 10) == 10
#guard Timing.limit 0 10 512 (some 10) == 512
#guard Timing.limit 0 11 512 (some 10) == 0
#guard Timing.limit (10^80) 1 512 none == 512

private def verifies (age : Nat) (ds : List Nat) :=
  (Timing.verify one (policy 5 "A") (policy 5 "B") id active age price ds).isSome

#guard verifies 4 [0,1]
#guard !verifies 4 [0,0]
#guard !verifies 4 [0,2]
#guard !verifies 4 [1,1]
#guard !verifies 4 [0]
#guard !verifies 4 [0,1,1]
#guard !verifies 5 [0,1]
#guard (Timing.verify one (policy 5 "A") (policy 5 "A") id active 4 price [0,1]).isNone

-- A zero gap can hide the sole difference between the two machines.
-- Keep a positive representative positive even before the deadline.
private def resets : Ordinary.Model := {policy 5 "A" with sameStage := fun _ _ => false}
private def tick : Distinguish.Word := [(1,event "Tick")]
#guard (Timing.verify one (policy 5 "A") resets id active 0 tick [0]).isNone
#guard (Timing.verify one (policy 5 "A") resets id active 0 tick [1]).isSome
#guard match Timing.propose one (policy 5 "A") active 0 tick with
  | .ok [dt] => 0 < dt && dt ≤ 5
  | _ => false

-- A different refusal reason can instead be visible even at zero.
#guard (Timing.verify one (policy 5 "A") (policy 5 "B") id active 0 [(1,event "Claim")] [0]).isSome

-- Undo is disabled on both machines. No sequence of arrival times
-- can make this a valid turn, and there is no matrix to solve.
#guard (Timing.constraints gap (policy 5 "A") active 0 [(0,.undo)]).isNone
#guard match Timing.propose gap (policy 5 "A") active 0 [(0,.undo)] with
  | .error .replay => true
  | _ => false

-- With a reset the upper bound also matters. An earlier gap must grow
-- to make the final wake possible. Waiting longer before Start cannot help.
private def wake : Distinguish.Word :=
  [(0,event "Start"),(0,event "Tick"),(0,event "Tick"),(6,.wake)]
#guard (Timing.propose one (policy 5 "A") Ordinary.start 0 wake).toOption.isNone
#guard (Timing.propose gap (policy 5 "A") Ordinary.start 0 wake).toOption.isSome
#guard (Timing.verify gap (policy 5 "A") (policy 5 "B") id Ordinary.start (10^60) wake
  [7,1,2,3]).isSome
#guard (Timing.verify gap (policy 5 "A") (policy 5 "B") id Ordinary.start (10^60) wake
  [7,1,1,3]).isNone

-- Enumerate every next gap instead of computing a bound or calling the
-- placement solver. A wake is legal only strictly beyond the deadline.
private def enumerate (r : Range) (d : Nat) (expiry : Bool) : Nat → Nat → Bool
  | 0,age => if expiry then age > d else age ≤ d
  | n+1,age => age ≤ d && (List.range (r.high+1)).any fun dt =>
      dt ≥ r.low && enumerate r d expiry n (age+dt)

private def compare (r : Range) (d age n : Nat) (reset expiry : Bool) : IO Bool := do
  let a := policy d "A"
  let b := policy d "B"
  let input := if reset then Ordinary.start else active
  let turns := if expiry then n+1 else n
  let body := List.replicate turns (0,event "Tick") ++
    [if expiry then (d+1,.wake) else (0,event "Claim")]
  let path := if reset then (0,event "Start") :: body else body
  let possible := if reset then enumerate r d expiry (turns+1) 0 else
    (List.range (d+1)).any fun i => i ≥ age && enumerate r d expiry turns i
  let proposed ← match Timing.propose r a input age path with
    | .ok ds => pure (some ds)
    | .error .noSchedule => pure none
    | .error .replay => throw <| IO.userError "Failed to evaluate a timing probe"
    | .error .unknown =>
      throw <| IO.userError s!"No placement verdict d={d} age={age} n={n} gap={r.low}..{r.high} reset={reset} expiry={expiry}"
  let confirmed := proposed.bind (Timing.verify r a b id input age path)
  let bound := n+1 ≤ Timing.limit r.low age 512 (some d)
  if proposed.isSome != possible || confirmed.isSome != possible ||
      (!reset && !expiry && decide bound != possible) then
    throw <| IO.userError s!"Timing mismatch d={d} age={age} n={n} gap={r.low}..{r.high} reset={reset} expiry={expiry} waits={proposed}"
  return possible

-- Fix every arrival, including backwards time and ties. Filing resets
-- the live age, Tick keeps it. The two later hints can require age zero,
-- positive age on the same side of expiry, or an expired arrival.
private def coordinates : IO Unit := do
  let mut total := 0
  let mut legal := 0
  for d in [:4] do
    for first in [:2] do
      for tick in [:5] do
        for last in [:5] do
          for r in [fixed 0,fixed 1,gap] do
            let path := [(first,event "Start"),(tick,event "Tick"),(last,.wake)]
            let some z := Timing.constraints r (policy d "A") Ordinary.start 0 path
              | throw (IO.userError "missing matrix")
            for a in [:5] do
              for b in [:5] do
                for c in [:5] do
                  let ages := #[0,a,b,c]
                  let actual := z.all fun bound =>
                    let t := fun i => Int.ofNat (ages[i]?.getD 0)
                    decide (t bound.i - t bound.j ≤ bound.k)
                  let fits := fun low high => low ≤ high && r.low ≤ high-low && high-low ≤ r.high
                  let side := fun hint now =>
                    (hint == 0 || 0 < now) && decide (hint ≤ d) == decide (now ≤ d)
                  let expected := (first == 0 || 0 < a) && fits a b && fits b c &&
                    side tick (b-a) && side last (c-a)
                  unless actual == expected do
                    throw <| IO.userError s!"Incorrect constraints at {ages} for {first}, {tick}, {last}, deadline {d}"
                  total := total+1
                  if actual then legal := legal+1
  unless total == 75000 && 0 < legal && legal < total do throw (IO.userError "Incomplete coordinate grid")
  IO.println s!"{total} placements agree with direct age arithmetic. {legal} fit every bound."

def main : IO Unit := do
  coordinates
  let mut count := 0
  let mut accepted := 0
  let mut exact := 0
  for d in [:6] do
    for low in [:4] do
      for width in [:4-low] do
        let high := low+width
        let r : Range := ⟨low,high,Nat.le_add_right ..⟩
        for n in [:6] do
          for expiry in [false,true] do
            for age in [:8] do
              let reset := age == 7
              let start := if reset then 10^60 else age
              if ← compare r d start n reset expiry then accepted := accepted+1
              count := count+1
              if low == high then exact := exact+1
  unless count == 5760 && exact == 2304 do throw (IO.userError "Incomplete timing grid")
  IO.println s!"{count} schedules agree with gap enumeration, including {exact} fixed gaps. {accepted} replay and {count-accepted} are impossible."
