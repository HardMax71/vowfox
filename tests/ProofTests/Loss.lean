import Fox.Migration.Entitlement.Cycle

open Fox Fox.Migration Fox.Migration.Entitlement Fox.Equivalence Fox.Equivalence.Ordinary

#print axioms Loss.earliest
#print axioms Loss.sound

private def clause : Clause := ⟨"Member","points",floorTest,.running⟩
private def rules : Rules := [("Credit",clause)]
private def record (s : String) : Record := ⟨s,[]⟩
private def saved (s : String) : State := ⟨record s,[]⟩
private def credit (n : Int) : Record := ⟨"Credit",[("points",.num n)]⟩
private def inputs : List Event := [.event (record "Go"),.undo,.wake]
private def go (dt : Nat) : Loss.Input inputs := (dt,⟨.event (record "Go"),by simp [inputs]⟩)
private def back : Loss.Input inputs := (0,⟨.undo,by simp [inputs]⟩)

-- The deadline only permits entry at ages up to and including 10.
-- A reversible debit must be undone before the next debit can occur.
private def policy (old : Bool) : Ordinary.Model where
  run s e :=
    if e.tag == "Expiry" then some (.commit (record "Closed") [])
    else if s.tag == "Start" then some (.commit (record "Open") [credit (if old then 50 else 52)])
    else if s.tag == "Open" then some (.commit (record "Paid") [credit (if old then 50 else 49)])
    else some (.reject "Closed")
  reversible s _ := s.tag == "Open"
  sameStage s t := s.tag == t.tag
  canUndo := true
  delay s := if s.tag == "Start" then some 10 else none
  expiry := some (record "Expiry")

private def path := [go 0,go 0,back,go 0,back,go 0]
private def checkAt (age : Nat) (xs : List (Loss.Input inputs)) :=
  Loss.check "Credit" "points" (policy true) (policy false) (saved "Start",age) xs

#guard checkAt 10 path == some ⟨4,200,199⟩
#guard (checkAt 11 path).isNone
#guard (checkAt 10 (go 1 :: path.tail)).isNone
#guard (checkAt 10 (path.take 5)).isNone
#guard (checkAt 10 (List.replicate 6 (go 0))).isNone
#guard (Loss.verify rules (policy true) (policy false) (saved "Start",11) path).isNone
#guard (Loss.verify [("Credit",{clause with test := ceilingTest})]
  (policy true) (policy false) (saved "Start",10) path).isNone
#guard (Loss.verify rules (policy true) {policy false with canUndo := false}
  (saved "Start",10) path).isNone
#guard (Cycle.propose rules (policy true) (policy false) inputs (saved "Start",11)).isNone
#guard (Cycle.propose rules (policy true) (policy false) inputs (saved "Start",10)).any fun xs =>
  xs.length == 6 && checkAt 10 xs == some ⟨4,200,199⟩

-- A profitable last payment cannot erase a dip in the same turn.
#guard Loss.first [50,50,50] [92,7,90] == some ⟨2,100,99⟩
#guard (Loss.first [50,50] [90]).isNone
#guard (Loss.first [] []).isNone

-- Independent enumeration uses prefix sums from scratch, including
-- negative amounts and ties. There are 1+9+81+729+6561 such pairs.
private def direct (a b : List Int) : Option Loss.Deficit := Id.run do
  for i in [1:a.length+1] do
    let x := (a.take i).sum
    let y := (b.take i).sum
    if y < x then return some ⟨i,x,y⟩
  return none

-- A second family charges one point on expiry and rearms the timer
-- in the same turn. An earlier input in Live merely refuses.
private def timed (entry period bonus : Nat) (old : Bool) : Ordinary.Model where
  run s e :=
    match s.tag, e.tag with
    | "Start", "Expiry" => some (.commit (record "Closed") [])
    | "Start", _ => some (.commit (record "Live") [credit (if old then 1 else 1 + bonus)])
    | "Live", "Expiry" => some (.commit (record "Due") [credit (if old then 1 else 0)])
    | "Due", _ => some (.commit (record "Live") [])
    | _, _ => some (.reject "Wait")
  reversible _ _ := false
  sameStage s t := s.tag == t.tag
  canUndo := false
  delay s := if s.tag == "Start" then some entry else if s.tag == "Live" then some period else none
  expiry := some (record "Expiry")

private def timerCheck (entry age period bonus : Nat) : Bool := Id.run do
  let a := timed entry period bonus true
  let b := timed entry period bonus false
  let root := (saved "Start",age)
  let es : List Event := [.event (record "Go")]
  let some word := Cycle.propose rules a b es root | return age > entry
  if age > entry then return false
  let some hit := Loss.verify rules a b root word | return false
  let delays := 0 :: List.replicate (bonus+1) (period+1)
  let early := word.map fun x => (min period x.1,x.2)
  return word.map Prod.fst == delays && hit.val.credit == bonus+2 &&
    hit.val.prior == (bonus : Int)+2 && hit.val.proposed == (bonus : Int)+1 &&
    (Loss.verify rules a b root early).isNone

def main : IO Unit := do
  for entry in [0,1,3,10^30] do
    for age in [0,1,2,3,4,10^30,10^30+1] do
      for period in [0,1,7,10^30] do
        for bonus in [0,1,7] do
          unless timerCheck entry age period bonus do
            throw (IO.userError s!"Wrong schedule at {entry}, {age}, {period}, {bonus}")
  IO.println "336 timed cases agree across entry, expiry, reset and first loss."
  let mut series : List (List Int) := [[]]
  let mut tested := 0
  for _ in [:5] do
    for a in series do
      for b in series do
        unless Loss.first a b == direct a b do
          throw (IO.userError s!"Prefix disagreement on {a} versus {b}")
        tested := tested+1
    series := series.flatMap fun xs => [-2,0,3].map (· :: xs)
  unless tested == 7381 do throw (IO.userError s!"Unexpected count {tested}")
  IO.println "7,381 stream pairs agree. Only an on-time opening and the right undos can expose the loss."
