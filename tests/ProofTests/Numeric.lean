import TestSupport.Proof

open Fox TestSupport

private def compareNumeric (v : Flow.Analysis) : IO Unit := do
  expect v.numeric.isNone "expected exhaustive search"
  let g := v.graphs.head!
  let plan ← IO.ofExcept (Flow.Numeric.discover v.model)
  let mut indices := #[]
  for pop in g.nodes do
    let some i := plan.nodes.findIdx? (·.contains pop)
      | throw <| IO.userError "missing interval"
    indices := indices.push i
  expect (indices.toList.eraseDups.length == plan.nodes.size) "unreachable interval"
  for i in [:g.nodes.size] do
    let edges := (g.edges[i]!.map (fun j => indices[j]!)).eraseDups.mergeSort
    expect (edges == plan.rows[indices[i]!]!.edges.mergeSort) s!"interval changed successors of {i}"

-- Different participants need different cuts. Reusing the cart's single
-- interval here would lose the desk's review branch.
private def numericThresholds (prices : String) : IO Unit := do
  let limit ← read "limit"
  let mixed := "flow Mixed {
    use Shop.Limit as Desk finish Auto | Review
    use Shop.Checkout as Cart finish Shipping | Review
    accept Desk.Desk.Request
    accept Cart.Shop.Hold
    accept Cart.Checkout.Paid
    check possible(Cart.Shipping and Desk.Review)
    check possible(Cart.Review and Desk.Auto)
    check eventually(finished) }"
  let v ← IO.ofExcept (Flow.reconstruct mixed [limit,prices])
  expect (v.numeric.isSome && v.graphs.head!.nodes.size == 15) "mixed numeric thresholds"
  let small := (limit.replace "50000" "4").replace "5000" "3"
  compareNumeric (← IO.ofExcept (Flow.reconstruct mixed [small,prices]))
  let triple := "flow Triple {
    use Shop.Limit as A finish Auto | Review
    use Shop.Limit as B finish Auto | Review
    use Shop.Limit as C finish Auto | Review
    accept A.Desk.Request
    accept B.Desk.Request
    accept C.Desk.Request
    check AF(finished) }"
  compareNumeric (← IO.ofExcept (Flow.reconstruct triple [small]))

-- Match payments against the addressed participant even when both carts
-- share the same session. A tied expiry must drain before the next payment.
private def pairedPayments (m : Flow.Model) : IO Unit := do
  let send := fun (p : Flow.Population) (delay : Nat) (who tag : String) (fields : Values) =>
    IO.ofExcept (Flow.Host.dispatch m p
      ⟨0,Flow.Host.atDelay m p[0]! delay,(who,⟨tag,fields⟩)⟩)
  let fields := fun (id price : Int) => [("session",Expr.num id),("amount",Expr.num price)]
  let commit := fun (r : IO (Option Flow.Batch)) => do
    let some b ← r | throw <| IO.userError "unexpected refusal"
    pure b
  let left ← commit (send (Flow.initial m 1) 0 "Cart" "Shop.Hold" (fields (-1) 4900))
  for id in [-1,-2] do
    let both ← commit (send left.population 0 "Second" "Shop.Hold" (fields id 490))
    let pay := fun p delay n => send p delay "Second" "Checkout.Paid" (fields id n)
    expect (← pay both.population 0 4900).isNone "used the other cart's amount"
    let paid ← commit (pay both.population 1800000 490)
    expect ((paid.population[0]!.lookup "Second").get!.state.tag == "Shipping") "deadline inclusive"
    let first ← commit (send both.population 1800001 "Cart" "after" [])
    fails "not permitted" (discard <| pay first.population 0 490)
    let second ← commit (send first.population 0 "Second" "after" [])
    let late ← commit (pay second.population 0 490)
    expect (late.work == [("Second",⟨"Desk.Reconcile",fields id 490⟩)]) "wrong review request"
    expect ((late.population[0]!.lookup "Cart").get!.state.tag == "Released") "wrong cart changed"

private def pairedNumericTests (dir : System.FilePath) (prices : String) : IO Unit := do
  let source ← read "advanced/paired-checkout"
  let small := ((prices.replace "999.99" "0.03").replace "49.00" "0.03").replace "4.90" "0.02"
  compareNumeric (← IO.ofExcept (Flow.reconstruct source [small]))
  numericThresholds small
  let capped := (source.replace "accept Cart.Shop.Hold"
    "capacity Reservations 1 when Cart.Held | Second.Held\n  accept Cart.Shop.Hold").replace
    "possible(Cart.Held and Second.Held)" "always(not (Cart.Held and Second.Held))"
  compareNumeric (← IO.ofExcept (Flow.reconstruct capped [small]))
  let pair ← Flow.analyze "docs/examples/advanced" source
  expect (pair.numeric.isSome && pair.graphs.head!.nodes.size == 61) "two wide checkout prices"
  pairedPayments pair.model
  pair.writeReviewed dir false
  let view ← IO.FS.readFile (dir / "PairedCheckout-Flow.review.md")
  expect (view.contains "Cart.Held(session = -1, amount = 1..99999), Second.Held(session = -2, amount = 1..99999)")
    "each participant needs its own range in the review"
  let path := dir / "Pair.lean"
  IO.FS.writeFile path pair.certificate
  kernelCheck path
  IO.println "Paired amounts, shared and distinct keys, capacity and simultaneous expiry OK"

private def numericFlowTests : IO Unit := IO.FS.withTempDir fun dir => do
  let refund ← read "refunds"
  let limit ← read "limit"
  let v ← Flow.analyze "docs/examples" refund
  expect (v.numeric.isSome && v.graphs.head!.nodes.size == 3) "wide refund range"
  let bad := refund.replace "possible(Desk.Review)" "always(not Desk.Review)"
  fails "amount = 5000" (discard <| Flow.analyze "docs/examples" bad)
  let check := fun src => Flow.reconstruct refund [src]
  let .error msg := check (limit.replace "when amount <" "when amount + 1 <")
    | throw <| IO.userError "unsafe partition of arithmetic guard"
  expect (msg.contains "inconclusive") "arithmetic guard must fall back safely"
  let large ← IO.ofExcept (check (limit.replace "50000" "1000000000"))
  let p := Flow.initial large.model 1
  let a : Flow.Host.Attempt := ⟨0,p[0]!,("Desk",⟨"Desk.Request",[("amount",.num 1000000000)]⟩)⟩
  let some batch ← IO.ofExcept (Flow.Host.dispatch large.model p a)
    | throw <| IO.userError "refused upper bound"
  expect (batch.population[0]!.head!.2.state.tag == "Review") "wrong branch at upper bound"
  for fs in [[],[("amount",Expr.num 0)],[("amount",.num 1000000001)],[("other",.num 1)],
      [("amount",.op "+" (.num 1) (.num 1))],[("amount",.num 1),("amount",.num 2)]] do
    let bad := {a with input := ("Desk",⟨"Desk.Request",fs⟩)}
    fails "not permitted" (discard <| IO.ofExcept (Flow.Host.dispatch large.model p bad))
  let path := dir / "Refunds.lean"
  IO.FS.writeFile path v.certificate
  kernelCheck path
  -- Keep the source, claims and graph intact, but falsify one interval.
  let damaged := v.certificate.replace "y ≤ 4999" "y ≤ 5000"
  expect (damaged != v.certificate) "stale numeric mutation"
  IO.FS.writeFile path damaged
  fails "Lean did not certify" (kernelCheck path)
  let source ← read "advanced/checkout"
  let checkout ← Flow.analyze "docs/examples/advanced" source
  expect (checkout.numeric.isSome && checkout.graphs.head!.nodes.size == 5) "wide timed checkout"
  let prices ← read "advanced/stripe"
  let scale := fun hi => Flow.reconstruct source
    [(((prices.replace "999.99" hi).replace "49.00" "0.03").replace "4.90" "0.02")]
  compareNumeric (← IO.ofExcept (scale "0.07"))
  -- Both prices fit the payload limit. One exceeds the configuration
  -- budget and the other exceeds the cumulative attempt budget.
  for hi in ["20.00","2.00"] do
    let compact ← IO.ofExcept (scale hi)
    expect (compact.numeric.isSome && compact.graphs.head!.nodes.size == 5) s!"checkout through {hi}"
  let c := Flow.initial checkout.model 1
  let post := fun (c : Flow.Population) (tag : String) (key amount : Int) =>
    IO.ofExcept (Flow.Host.dispatch checkout.model c
      ⟨0,c[0]!,("Cart",⟨tag,[("session",.num key),("amount",.num amount)]⟩)⟩)
  let some held ← post c "Shop.Hold" (-1) 4900 | throw <| IO.userError "hold refused"
  for (key,n) in [(-2,4900),(-1,490)] do
    expect (← post held.population "Checkout.Paid" key n).isNone "mismatched payment"
  let some paid ← post held.population "Checkout.Paid" (-1) 4900 | throw <| IO.userError "payment refused"
  expect (paid.population[0]!.head!.2.state.tag == "Shipping") "matching payment"
  let wrong := source.replace "always(not deadlock)" "always(not Cart.Review)"
  fails "+1800001 ms" (discard <| Flow.analyze "docs/examples/advanced" wrong)
  let path := dir / "Checkout.lean"
  IO.FS.writeFile path checkout.certificate
  kernelCheck path
  pairedNumericTests dir prices
  IO.println "Numeric intervals, matching payments, expiry and changed evidence OK"

def main : IO Unit := numericFlowTests
