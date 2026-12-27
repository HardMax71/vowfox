---
title: Claims across a history
sidebar:
  label: Check a history
  order: 3
---

A manager approves a refund twice. The [shop](../../../../examples/refund.vow) requests payment on the first approval during review and refuses the second. Replaying that example leaves a broader question. Could a longer sequence of events make the shop request payment twice for the same claim?

## One payment per claim

A valid record can still be unreachable. The [cover](../language/contracts.md#can-this-case-happen) named `AtLimit` asks for one sequence starting with a fresh claim. Opening the claim with equal amounts and passing inspection gives a witness.

A limit of one payment request per claim has to hold for every permitted history. Let $$N(h)$$ count all occurrences of `Refunds.Pay` in history $$h$$, even duplicates in one decision.

$$
\forall h \in \mathcal{H}.\quad N(h) \le 1
$$

For this process, give a fresh claim one payment to spend. The allowance $$B$$ stays at one during inspection and review. It drops to zero when the shop requests payment or declines the refund.

Each transition from $$s$$ to $$t$$ that requests $$k$$ payments must satisfy

$$
k + B(t) \le B(s).
$$

Add the inequalities along any history. The intermediate allowances cancel, so the total number of requests plus the final allowance can't exceed one. The final allowance is nonnegative.

Vowfox can also [explore histories](../../../../Fox/History/Paths.lean) directly and [check the request count](../../../../Fox/History/Checks.lean) along each path. [Undo and journal edits](../../../../Fox/History/Cycle/Projection.lean) need a separate argument because restoring a record can increase a counter without retracting any work already sent.

## Numbered attempts

A customer wants to stop a shipment. The warehouse refuses the first cancellation. The shop tries again. If it reuses the first request number, a delayed confirmation could refund an order that is still on its way. The pair `(order, attempt)` identifies the request.

Consider the warehouse requests in [Fulfillment](../../../../examples/replay/fulfillment.vow). While packing, a saved attempt number of 2 means the shop can still send request 2. While cancelling, the same number means the shop has already sent it. Moving to human review leaves the cancellation pending.

For a key component in $$[L,H]$$, number its possible values from 1 to $$C=H-L+1$$. Let $$B(s)$$ bound the numbers issued so far. It starts at zero. For a saved field $$x$$, the checker tries $$x-L+1$$ while the exchange is pending and $$x-L$$ otherwise. A stage that drops the field gets the full bound $$C$$.

For each commit from $$s$$ to $$t$$ that sends one request with number $$j$$, the checker asks whether the guard guarantees

$$
B(s) < j \le B(t) \le C.
$$

Without a send it requires $$B(s) \le B(t) \le C$$. The [Lean proof](../../../../Fox/History/Cycle/Attempts.lean) shows by induction that every earlier number is smaller than the new one and the request count stays at most $$C$$. Skipping numbers is safe. A per-case limit below $$C$$ needs another argument.

The checker tries the first bounded numeric component of the exchange key. This argument covers ordinary commits and expiries with at most one send on that exchange per step. If a local inequality fails, [certificate replay](../../../../Fox/History/Cycle/Induction.lean) requires the full direct search. A local failure alone could describe an unreachable record.

[Replay the delayed confirmation](../verification/checks/recorded-cases.md#replay-a-cancellation) or [check a delivery retry after a crash](delivery.md).
