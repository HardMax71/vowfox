---
title: Recovering an interrupted delivery
sidebar:
  label: Recover a delivery
  order: 4
---

A [paid order](../../../examples/replay/orders.fox) produces a `Warehouse.Ship` request. The warehouse saves it. The shop crashes before it can record the acknowledgement. On restart, the shop needs to know whether a retry would create another packing job.

## Delivery after a crash

For one sender and case, replay the commands from the initial store. Let $$W$$ be the ordered requests that [`Delivery.requests`](../../../../Fox/Application/Delivery.lean) builds from the resulting batches. Each request carries the turn number, its position in that turn and the encoded payload. Turn numbers start at one and advance even on a turn with no requests. Positions start at zero in each turn.

The sender has recorded acknowledgements for $$d$$ requests. A receiver can save a request just before the sender crashes. On restart, the receiver may have one extra receipt.

Given $$r$$ receipts from the same point in time, [`Delivery.reconcile`](../../../../Fox/Application/Delivery.lean) checks

$$
\begin{gathered}
r \in \{d,d+1\},\qquad r \le |W|, \\
\operatorname{requests}(\mathrm{receipts}) = W[0:r].
\end{gathered}
$$

For a deterministic receiver update $$f$$ and initial state $$s_0$$, [`Delivery.reconcile_sound`](../../../../Fox/Application/Delivery.lean) gives the checked state

$$
s_r = \operatorname{foldl}(f,s_0,W[0:r]).
$$

The generated theorem `deliveryVerified` relates this result to the first $$r$$ requests in the replayed outbox. The checker compares the encoding of each intermediate state with its saved snapshot. Use encodings that distinguish every payload and state the receiver needs to tell apart.

In the order above, the shop has zero acknowledgements and the warehouse has one receipt. The request on that receipt must match the first entry in the shop’s outbox. This establishes what the warehouse recorded. Confirming shipment would require a separate event.

## Several requests in flight

For several requests in flight, let $$s$$ be the number sent. [`Delivery.resume`](../../../../Fox/Application/Delivery.lean) checks $$d \le r \le s \le |W|$$ and the same prefix and snapshot conditions. It restores the receiver's state and duplicate checks, advances the acknowledgement count to $$r$$, and returns $$W[r:]$$ for delivery. For example, if the sender sent three requests and recorded no acknowledgements, two valid receipts leave one request to retry. A gap or a reordered receipt fails the check.

Two identical payloads at different positions both count. A retry of the same ID and payload counts once while the receiver retains its receipt. The theorem `Delivery.retry` allows any number of intervening accepted deliveries. These results concern the recorded updates. Eventual delivery depends on the workers and the receiving service.

[Connect the generated decision to storage and delivery](../verification/generated-code/service.md).
