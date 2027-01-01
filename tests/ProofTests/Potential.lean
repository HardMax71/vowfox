import Fox.Migration.Entitlement.Cycle
import Fox.Migration.Review

open Fox Fox.Migration Fox.Migration.Entitlement Fox.Equivalence.Ordinary

#print axioms account_totals
#print axioms Potential.sound
#print axioms Potential.changes_append
#print axioms Potential.lower_surplus
#print axioms Honours.floor
#print axioms Review.entitlements

private def clause : Clause := ⟨"Member","points",floorTest,.running⟩
private def rules : Rules := [("Credit",clause)]
private def credit (n : Int) : Record := ⟨"Credit",[("points",.num n)]⟩
private def frame (s : String) : State := ⟨⟨s,[]⟩,[]⟩
private def inputs : List Event := [.event ⟨"A",[]⟩,.event ⟨"B",[]⟩]
private def indexOf (s : Record) : Nat := if s.tag == "A" then 0 else 1

-- The event picks a destination. An absent edge causes a refusal, so
-- the same independent path enumeration applies after removing refusals.
private abbrev Matrix := List (Option Int)
private def machine (g : Matrix) (old : Bool) : Model where
  run s e := match g[2*indexOf s + indexOf e]?.join with
    | none => some (.reject "Closed")
    | some w => some (.commit e [credit (if old then 50 else 50+w)])
  reversible _ _ := false
  sameStage s t := s.tag == t.tag
  canUndo := false

private def cycle : Matrix := [none,some 42,some (-40),none]
private def original := machine cycle true
private def revised := machine cycle false
private def pending := frame "A"
private def active := frame "B"
private def table : Bounds := [(pending,0),(active,40)]

#guard Potential.check rules original revised inputs pending table
#guard !Potential.check rules original revised inputs active table
#guard !Potential.check rules original revised inputs pending [(pending,0)]
#guard !Potential.check rules original revised inputs pending [(pending,1),(active,40)]
#guard !Potential.check rules original revised inputs pending [(pending,0),(active,39)]
#guard !Potential.check rules original revised inputs pending [(pending,0),(active,43)]
#guard !Potential.check rules original {revised with delay := fun _ => some 1} inputs pending table
#guard !Potential.check rules original {revised with reversible := fun _ _ => true} inputs pending table
#guard !Potential.check [("Credit",{clause with test := ceilingTest})] original revised inputs pending table
#guard !Potential.check [("Credit",clause),("Other",clause)] original revised inputs pending table

private def batch (xs : List Int) : Model :=
  {original with run := fun s _ => some (.commit s (xs.map credit))}

#guard Potential.changes [(50,10),(50,92)] == (2,-40)
#guard Potential.changes [(50,92),(50,10)] == (2,0)
#guard Potential.check rules (batch [50,50]) (batch [92,10]) inputs pending [(pending,0)]
#guard !Potential.check rules (batch [50,50]) (batch [10,92]) inputs pending [(pending,0)]
#guard !Potential.check rules (batch [50,50]) (batch [100]) inputs pending [(pending,0)]

-- Positive net change can conceal a loss in the first request.
#guard (Cycle.plan rules (batch [50,50]) (batch [10,92]) inputs (pending,0)).any
  (fun plan => plan.word.length == 1 && !plan.fallback)
#guard (Cycle.plan rules (batch [50,50]) (batch [92,10]) inputs (pending,0)).isNone

-- Even a successful ordinary proposal must cover an input that restores
-- another stage from the saved undo stack. The first claim then loses 40.
private def past : State := ⟨pending.current,[active.current]⟩
private def undoable (m : Model) : Model := {m with canUndo := true}
#guard Potential.check rules (undoable original) (undoable revised) (.undo :: inputs) pending table
#guard !Potential.check rules (undoable original) (undoable revised) (.undo :: inputs) past
  ((past,0) :: table)

-- A silent transition carries the obligation from C back to B. The last
-- batch is profitable in total but starts with a 40-unit loss.
private def delayed (old : Bool) : Model :=
  let run (s _ : Record) : Option Answer :=
    if s.tag == "A" then some (.commit active.current [credit (if old then 50 else 92)])
    else if s.tag == "B" then some (.commit ⟨"C",[]⟩ [])
    else some (.commit s (if old then [credit 50,credit 50] else [credit 10,credit 92]))
  {original with run}

private def carries : Bool := Id.run do
  let some (found,_) := Potential.propose rules (delayed true) (delayed false) inputs pending
    | return false
  let value (s : State) := (found.find? fun row => decide (row.1 = s)).map Prod.snd
  return value pending == some 0 && value active == some 40 && value (frame "C") == some 40 &&
    Potential.check rules (delayed true) (delayed false) inputs pending found

#guard carries
#guard !Potential.check rules (delayed true) (delayed false) inputs pending
  [(pending,0),(active,0),(frame "C",40)]

-- Exhaustive only on this grid. Delete non-losing returns to the
-- initial vertex. The other vertex can receive at most 40, then
-- lose at least 20 on each negative loop. Three such loops suffice.
private def safe (g : Matrix) (s : Nat) (balance : Int) : Nat → Bool
  | 0 => true
  | k+1 => [0,1].all fun t => match g[2*s+t]?.join with
    | none => true
    | some w => balance+w ≥ 0 && safe g t (balance+w) k

private def verified (g : Matrix) (s : State) : Bool := Id.run do
  let a := machine g true
  let b := machine g false
  let some (bounds,_) := Potential.propose rules a b inputs s | return false
  return Potential.check rules a b inputs s bounds

-- On two vertices the only reachable simple cycles are a loop at
-- either vertex and a round trip. A single bad edge need not repeat.
private def negativeCycle (g : Matrix) (i : Nat) : Bool := Id.run do
  let j := 1-i
  let weight (s t : Nat) := g[2*s+t]?.join
  if (weight i i).any (· < 0) then return true
  let some w := weight i j | return false
  return (weight j j).any (· < 0) || (weight j i).any (· + w < 0)

def main : IO Unit := do
  let choices : Array (Option Int) := #[none,some (-40),some (-20),some 0,some 20,some 40]
  let mut good := 0
  let mut cycles := 0
  for i in [:1296] do
    let g := [0,1,2,3].map fun k => choices[i / 6^k % 6]!
    for s in [pending,active] do
      let yes := verified g s
      unless yes == safe g (indexOf s.current) 0 4 do
        throw (IO.userError s!"Different result on {g} from {s.current.tag}")
      if yes then good := good+1
      let a := machine g true
      let b := machine g false
      let best := Cycle.plan rules a b inputs (s,0)
      unless best.isSome == !yes do
        throw (IO.userError s!"Missed loss or false alarm on {g} from {s.current.tag}")
      if let some picked := best then
        let some hit := Loss.verify rules a b (s,0) picked.word
          | throw (IO.userError s!"Failed to verify {g} from {s.current.tag}")
        if picked.fallback || picked.visits > Cycle.visitLimit ||
            hit.val.credit != picked.word.length ||
            !safe g (indexOf s.current) 0 (picked.word.length - 1) then
          throw (IO.userError s!"Wrong earliest loss on {g} from {s.current.tag}")
      -- With no edge visits, force the previous negative-cycle method.
      let fallback := Cycle.plan rules a b inputs (s,0) 0
      let word := fallback.map Cycle.Plan.word
      unless fallback.all (fun plan => plan.fallback && plan.visits == 0) do
        throw (IO.userError "Cycle did not respect its zero visit budget")
      unless word.isSome == negativeCycle g (indexOf s.current) do
        throw (IO.userError s!"Wrong cycle result on {g} from {s.current.tag}")
      if let some xs := word then
        let some hit := Loss.verify rules a b (s,0) xs
          | throw (IO.userError s!"No loss on {g} from {s.current.tag}")
        if yes || hit.val.credit != xs.length then
          throw (IO.userError s!"Wrong stopping point on {g} from {s.current.tag}")
        cycles := cycles+1
  unless cycles == 1664 do throw (IO.userError s!"Expected 1664 negative cycles, found {cycles}")
  unless good == 768 do throw (IO.userError s!"Expected 768 safe graphs, found {good}")
  IO.println "2,592 rooted graphs agree with direct enumeration. 768 pass closure. 1,824 shortest losses replay. 1,664 have a reachable negative cycle."
