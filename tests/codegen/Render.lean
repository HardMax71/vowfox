import Fox.Codegen

open Fox System

-- Additional cases for the compiler test job. Use the same typed inputs as
-- the production test generator. No target is used to test another target.
private def row (tag : String) (fields : Assignment := []) :=
  Record.mk tag (fields.map fun (f,n) => (f,Expr.num n))

private def send (tag : String) (fields : Assignment := []) := Runtime.Input.event (row tag fields)

private def single (m : Program) (s : Record) (e : Runtime.Input Record) (age : Nat := 0) :=
  Codegen.scenario m "boundary" s [(age,e)]

private def cases (m : Program) : Check (List Codegen.Scenario) := do
  let amounts := fun (a b : Int) => [("amount",a),("limit",b)]
  let pair := fun (a b : Int) => [("orderId",a),("order_id",b)]
  let mut result := #[]
  match m.name with
  | "Shop.Returns" =>
    let states := [row "fresh", row "Pending" (amounts 5000 5000), row "Review" [("amount",5000)],
      row "Requested", row "Declined"]
    let events := [send "Desk.Open" (amounts 4999 5000), send "Inspector.Passed",
      send "Inspector.Failed", send "Manager.Approve", send "Manager.Refuse"]
    for s in states do
      for e in events do result := result.push (← single m s e)
    let values := [1,4999,5000,5001,50000]
    for a in values do
      for b in values do
        result := result.push (← single m (row "Pending" (amounts a b)) (send "Inspector.Passed"))
  | "Help.Handoff" =>
    for e in [.wake, send "AI.Answer", send "AI.Unsure"] do
      for age in [0,300000,300001,10^20] do
        result := result.push (← single m (row "Waiting") e age)
  | "Project.Allocation" =>
    let reserve := fun (n : Int) => send "Owner.Reserve" [("units",n)]
    for e in [.undo,send "Owner.Publish",reserve 0,reserve 30,reserve 31] do
      result := result.push (← Codegen.scenario m "undo stack" (row "fresh")
        [(0,send "Owner.Open" [("limit",50)]),(0,reserve 10),(0,reserve 10),(70,e)])
  | "Orders.Fulfillment" =>
    let state := row "Cancelling" [("order",1),("amount",4200),("attempt",1)]
    for order in [1,2] do
      for attempt in [1,2] do
        for age in [300000,300001] do
          let e := send "Depot.Stopped" [("order",order),("attempt",attempt)]
          result := result.push (← single m state e age)
  | "Shop.Checkout" =>
    let session := fun (price : Int) => [("session",1),("amount",price)]
    for amount in [4999,5000] do
      for age in [1800000,1800001] do
        result := result.push (← single m (row "Held" (session 4999)) (send "Checkout.Paid" (session amount)) age)
  | "Travel.Pickup" =>
    let key := [("message",1)]
    for tag in ["Sms.Sent","Sms.Unsuccessful"] do
      for age in [600000,600001] do
        result := result.push (← single m (row "Waiting" key) (send tag key) age)
  | "Names" =>
    result := result.push (← single m (row "fresh") (send "Desk.Open" (pair 3 1)))
    for fields in [pair 1 3,pair 3 1,pair 2 2] do
      result := result.push (← single m (row "Pending" fields) (send "Desk.Confirm"))
  | "Demo" =>
    for n in [1,2,3] do
      result := result.push (← single m (row "fresh") (send "Desk.Submit" [("class",n)]))
  | _ => pure ()
  return result.toList

private def sample (m : Program) (tag : String) (fields : Fields) : StateM StdGen Record := do
  let mut values := []
  for (f,ty) in fields do
    let (lo,hi) := Codegen.bounds m ty
    let edge ← modifyGet (randNat · 0 5)
    let inside ← modifyGet (randNat · lo hi)
    values := (f,Int.ofNat ([lo,hi].getD edge inside)) :: values
  return row tag values.reverse

private def randomCases (m : Program) : Check (List Codegen.Scenario) := do
  let some state := m.states.find? (·.1 == "Waiting") | throw "missing state Waiting"
  let some event := m.events.find? (·.1 == "Desk.Ask") | throw "missing event Desk.Ask"
  let draw := do return Codegen.probe m (← sample m state.1 state.2) (← sample m event.1 event.2)
  let probes := ((List.replicate 60 draw).mapM id |>.run (mkStdGen 1)).1
  return [{← Codegen.scenario m "random" (row "fresh") [(0,.wake)] with probes}]

-- Exercise the printers over the full scalar corpus without running a second
-- proof build. The CLI tests cover publication of a certified companion.
def main (args : List String) : IO Unit := do
  let out :: target :: files := args | throw <| IO.userError "expected output directory and sources"
  let some targets := Codegen.select target | throw <| IO.userError s!"bad target: {target}"
  let mut count := 0
  for file in files do
    let path := FilePath.mk file
    try
      let input ← loadSnapshot (path.parent.getD ".") (← readSource path)
      let model ← IO.ofExcept input.compile
      IO.ofExcept (Codegen.checkInput input)
      let normalized ← IO.ofExcept (Application.normalizeSnapshot input)
      let (name,library) ← IO.ofExcept (Application.emitSnapshot input)
      -- Before and after migration fixtures have the same module name.
      let mut dir := FilePath.mk out / "current"
      if ← (dir / (name ++ ".lean")).pathExists then dir := FilePath.mk out / "previous"
      if ← (dir / (name ++ ".lean")).pathExists then throw <| IO.userError s!"duplicate module {name}"
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / (name ++ ".lean")) library
      let extra ← IO.ofExcept (if model.name.startsWith "Random." then randomCases model else cases model)
      count := count + extra.length
      let cases ← IO.ofExcept (Codegen.scenarios model (← solve (Codegen.testQueries model).toArray))
      for target in targets do
        let dest := dir / (name ++ "." ++ target.ext)
        Codegen.writeTarget dir target model normalized (cases ++ extra)
        let recovered ← IO.ofExcept (Codegen.extract target (← Codegen.readFiles target dest) (some input))
        unless recovered == normalized do throw <| IO.userError s!"recovery mismatch in {dest}"
    catch e => throw <| IO.userError s!"{file}: {e}"
  IO.println s!"{count} extra scenarios against the Lean interpreter"
