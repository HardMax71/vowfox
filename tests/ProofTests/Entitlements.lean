import Fox.Migration.Entitlement

open Fox Fox.Migration.Entitlement Fox.Equivalence.Ordinary

private def bonus : Clause :=
  ⟨"Bonus","points",.op (.cmp .ge) (.var "newValue") (.op .add (.var "oldValue") (.num 2)),.group 2⟩
private def cheaper : Clause :=
  ⟨"Discount","points",.op (.cmp .lt) (.var "newValue") (.var "oldValue"),.each⟩
private def rules : Rules := [("Credit",bonus),("Match",bonus),("Fee",cheaper)]

private def pay (n : Int) (name := "Credit") : Record := ⟨name,[("points",.num n)]⟩
private def turn (work : List Record) : Option (Reply × State) :=
  some (([.commit start.current work],0),start)
private def refuse : Option (Reply × State) := some (([.reject "Closed"],0),start)
private def step (due : Pending) (old new : List Record) :=
  (advance rules due (turn old) (turn new)).map Prod.snd

-- The two ports can be interleaved. A refusal or another port cannot
-- settle an open pair. An individual fee remains independently protected.
private def owed : Pending := [("Match",⟨1,10,8⟩),("Credit",⟨1,10,9⟩)]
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
private def assess (window : Window) (test : Expr) (old new : List Int) (mode : Mode := .capped) :=
  let r := [("Credit",{bonus with test,window})]
  (advance r [] (turn (old.map (pay ·))) (turn (new.map (pay ·))) mode).isSome

#guard assess .running floorTest [10,10] [13,9]
#guard !assess .running floorTest [10,10] [9,13]
#guard assess .running ceilingTest [10,10] [9,11]
#guard !assess .running floorTest [50,50] [92,10]
#guard assess .running floorTest [50,50] [92,10] .exact
#guard !assess .running floorTest [50,50] [89,10] .exact
#guard assess (.group 3) bonus.test [10,10,10] [9,10,13]
#guard !assess (.group 3) bonus.test [10,10,10] [9,10,12]

def main : IO Unit := do
  for i in [0:625] do
    let ns := [0,1,2,3].map fun k => (9 + i / (5^k) % 5 : Nat)
    let [a,b,c,d] := ns | throw (IO.userError "wrong number of credits")
    let result := step [] (List.replicate 4 (pay 10)) (ns.map fun n => pay (Int.ofNat n))
    unless (result == some []) == decide (a+b ≥ 22 ∧ c+d ≥ 22) do
      throw (IO.userError s!"unexpected pair verdict at {ns}")
    let xs := ns.map Int.ofNat
    let old := List.replicate 4 (10 : Int)
    let floor := decide (a ≥ 10 ∧ a+b ≥ 20 ∧ a+b+c ≥ 30 ∧ a+b+c+d ≥ 40)
    let cap := decide (a ≤ 10 ∧ a+b ≤ 20 ∧ a+b+c ≤ 30 ∧ a+b+c+d ≤ 40)
    unless assess .running floorTest old xs == floor && assess .running ceilingTest old xs == cap &&
        assess (.group 3) bonus.test old xs == decide (a+b+c ≥ 32) do
      throw (IO.userError s!"unexpected cumulative verdict at {ns}")
  IO.println "All 625 four-credit sequences agree for pairs, triples, running floors and ceilings."
