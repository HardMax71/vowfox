import Fox.Migration.Entitlement

open Fox Fox.Migration.Entitlement Fox.Equivalence.Ordinary

private def bonus : Clause :=
  ⟨"Bonus","points",.op ">=" (.var "newValue") (.op "+" (.var "oldValue") (.num 2)),true⟩
private def cheaper : Clause :=
  ⟨"Discount","points",.op "<" (.var "newValue") (.var "oldValue"),false⟩
private def rules : Rules := [("Credit",bonus),("Match",bonus),("Fee",cheaper)]

private def pay (n : Int) (name := "Credit") : Record := ⟨name,[("points",.num n)]⟩
private def turn (work : List Record) : Option (Reply × State) :=
  some (([.commit start.current work],0),start)
private def refuse : Option (Reply × State) := some (([.reject "Closed"],0),start)
private def step (due : Pending) (old new : List Record) :=
  (advance rules due (turn old) (turn new)).map Prod.snd

-- The two ports can be interleaved. A refusal or another port cannot
-- settle an open pair. An individual fee remains independently protected.
private def owed : Pending := [("Match",10,8),("Credit",10,9)]
#guard step [] [pay 10,pay 10 "Match"] [pay 9,pay 8 "Match"] == some owed
#guard (advance rules owed refuse refuse).map Prod.snd == some owed
#guard step owed [pay 10 "Fee"] [pay 9 "Fee"] == some owed
#guard (step owed [pay 10 "Fee"] [pay 10 "Fee"]).isNone
#guard step owed [pay 10,pay 10 "Match"] [pay 13,pay 14 "Match"] == some []
#guard (step owed [pay 10,pay 10 "Match"] [pay 14,pay 13 "Match"]).isNone

-- Pairs are disjoint. A surplus on pair one cannot fund a loss on pair two.
#guard step [] (List.replicate 4 (pay 10)) [pay 13,pay 9,pay 9,pay 13] == some []
#guard (step [] (List.replicate 4 (pay 10)) [pay 13,pay 11,pay 9,pay 12]).isNone
#guard (step [] [pay 10,pay 10] [pay 22]).isNone
#guard (step [] [pay 10,pay 10 "Match"] [pay 13 "Match",pay 9]).isNone

-- Assess every sequence of four proposed credits in a small range
-- against two independent integer inequalities.
def main : IO Unit := do
  for i in [0:625] do
    let ns := [0,1,2,3].map fun k => (9 + i / (5^k) % 5 : Nat)
    let [a,b,c,d] := ns | throw (IO.userError "wrong number of credits")
    let result := step [] (List.replicate 4 (pay 10)) (ns.map fun n => pay (Int.ofNat n))
    unless (result == some []) == decide (a+b ≥ 22 ∧ c+d ≥ 22) do
      throw (IO.userError s!"unexpected pair verdict at {ns}")
  IO.println "All 625 four-credit sequences respect per-case pairing and reset."
