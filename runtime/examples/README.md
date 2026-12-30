# Decisions to try from the repository root

Build with `lake build`. The two Python checks need Python 3.11 or later and use only the standard library.

## Can a completed run still beat a cancellation?

[Integr8sCode](https://github.com/HardMax71/Integr8sCode/tree/59a557d68788cee9c6051835df220fc6c14f7c7e) distinguishes [requesting cancellation](https://github.com/HardMax71/Integr8sCode/blob/59a557d68788cee9c6051835df220fc6c14f7c7e/backend/app/services/execution_service.py#L227-L259) from [writing a terminal result](https://github.com/HardMax71/Integr8sCode/blob/59a557d68788cee9c6051835df220fc6c14f7c7e/backend/app/db/repositories/execution_repository.py#L32-L61). The first successful terminal write settles the run. [execution.fox](execution.fox) models that decision. The [observations](captures.json) come from five scenarios at the pinned revision. The test runs entirely on local fixtures.

```sh
python3 runtime/tests/execution.py .lake/build/bin/vowfox
```

1. The host checks access, reads the execution by ID and passes its status and one observed operation to the [adapter](adapter.py). It keeps the original result payload.
2. On `Running + Api.Cancel` the process requests `Bus.RequestCancel`. The host publishes the request against the same execution ID and leaves the stored status alone.
3. If completion arrives first, the decision changes the status to `Completed` and requests `Bus.Completed` followed by `Bus.ResultStored`. A later `Scheduler.ApplyCancel` is refused. In the opposite order, the status becomes `Cancelled` and a late result cannot overwrite it.
4. The [test](../tests/execution.py) compares status, refusal, write order and publication ports against all 18 observations. It uses a synthetic result payload to check the binding. It then changes just the running cancellation policy in a temporary source. In that experiment cancellation takes effect immediately and still requests scheduler cleanup. The same adapter now retains `Cancelled` when completion arrives.

The in-memory example checks the expected status before applying a decision. A real application must guard the write against its current data and arrange reliable publication. The example excludes authorisation, API response formatting, pod cleanup, retries of external work and interleavings within a single call. Replaying a captured ordering cannot establish concurrency safety.

## Did a change remove protection without changing a payment?

Each command below expects exit 1 for a reported change. Inspect `status` when using `--json`. A failed check also exits 1.

```sh
cli=.lake/build/bin/vowfox
f=runtime/examples/expenses.fox
sed 's/>= 10000/>= 20000/' "$f" | "$cli" diff "$f" -
sed 's/>= 10000/> 9999/' "$f" | "$cli" diff "$f" -
```

In [expenses.fox](expenses.fox), `ProtectDirector` no longer covers 10,000 through 19,999 cents after the first edit. `Check` still requires review. The second edit uses an equivalent condition on integer cents. In both edits the decisions agree. Keep the approved baseline when assessing a later change to `Check`.

In [payment.fox](payment.fox), both an advance and a final payment transfer money. A single cap on `Bank.Transfer` covers both stages. If a business treats an advance as a reservation instead, model the reservation separately. Distinct request names have separate counts.

## What does an extra minute buy?

Run from the repository root with a source build after v0.3.1. The two checkouts have identical entry files. Change the imported payment deadline and move its examples to the new boundary. Exit 1 with `status` equal to `changed` is expected.

```sh
shop=docs/examples/advanced
proposal=$(mktemp -d)
cp "$shop/checkout.fox" "$proposal/"
sed 's/30min/31min/g; s/1800001ms/1860001ms/g' "$shop/stripe.fox" > "$proposal/stripe.fox"
.lake/build/bin/vowfox diff --json "$shop/checkout.fox" "$proposal/checkout.fox"
```

Holding the order changes the wake hint immediately. Suppose the payment arrives 1,800,001 ms later. The old checkout first requires `Cart.wake`. Deliver that wake, then the payment at zero additional delay. The two calls request `Cart.Stock.Release` followed by `Cart.Desk.Reconcile`. Under the proposal a single call requests `Cart.Stock.Ship`.

In `changes[0]`, `steps` shows the same attempted input on each side. The old version's error explains the required ordering. `afterScheduling` shows how to respect that order. Replay its `before` calls against the approved bundle and `after` calls against the proposed bundle. These calls replace the final attempt. No action should be dispatched while comparing policies.

The [comparison test](../tests/comparison.py) packs both sides independently and checks every reply. It also changes shared capacity, a nested participant and two timers that expire together.

## Can a stale revision get merged?

```sh
f=docs/examples/advanced/github.fox
sed 's/Waiting | Approved | Tested | Ready/Waiting | Approved | Ready/g' "$f" |
  .lake/build/bin/vowfox diff "$f" -
```

Both definitions still have complete step coverage. In the edited definition, opening revision 7 and passing CI puts the gate in `Tested`. A push of revision 8 now falls through to the default refusal. Approving and merging revision 7 issues a stale request. The first five steps of the report show the actual answers from both definitions.

## Which facts and choices must survive?

[screen.fox](screen.fox) keeps coverage and readiness paired. The same two sets of scores can describe two weak reports or one weak and one strong report. In the second case the principal has to resolve the conflict using an observed band. The panel retains both choices for a borderline proposal.

[Approvals](../../docs/examples/approvals.fox) keeps voters by identity. The [comparison test](../tests/compare.py) withdraws one vote after a duplicate, tries an ineligible voter and checks that two distinct eligible votes are still needed. The host feeds the exact returned record back on the next turn. This example has bounded sets. It makes no claim about arbitrary group sizes or retrospective event corrections.
