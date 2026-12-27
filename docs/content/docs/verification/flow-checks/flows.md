---
title: Check a dispatch flow
sidebar:
  label: Purchases and packing
  order: 1
---

A customer places an order for delivery. The [store](../../../../../examples/dispatch/sale.vow) confirms the sale and sends `Packing.Prepare`. The [warehouse](../../../../../examples/dispatch/pack.vow) handles that request in the same step. It holds the only packing bench until `Warehouse.Packed` names the right parcel. It then frees the bench and asks the carrier to collect.

One case is one purchase. While the bench is in use, the store refuses a second purchase. The caller must try again. The last assertion in [Dispatch](../../../../../examples/dispatch/flow.vow) asks whether two parcels can ever occupy it together.

## What does a flow check cover?

```sh
./vow prove --out /tmp/shipping examples/dispatch/flow.vow
./vow verify examples/dispatch/flow.vow /tmp/shipping/Dispatch-Flow.lean
```

Open `/tmp/shipping/Dispatch-Flow.review.md`. The [dispatch flow](../../../../../examples/dispatch/flow.vow) has separate checks for one and two cases. Each row describes a reachable arrangement of the participants, a shortest way to get there and the possible next steps. A two-case check covers two cases. [Declare the population you need](shared.md#what-if-many-cases-share-an-agent) even when the compiler can use a smaller search.

## What counts as one step?

One successful batch is one step. The host processes internal deliveries in order. A refused internal delivery or a forbidden arrangement fails the check. Exceeding capacity blocks a batch. A blocked expiry is an error.

Only the selected case's clocks advance. Within that case, the earliest overdue timer takes priority and declaration order breaks ties. The scheduler drains pending expiries before accepting new work in any case. A successful expiry remains visible even if the following ordinary input is refused.

A refused external event, a blocked attempt and an idle wake-up add no step. A successful decision that saves the same state does. With no successor the last arrangement repeats indefinitely. An unfinished arrangement with no successor is a deadlock. Flow assertions assume no fairness.

## Read a path assertion

| Assertion | Question |
| --- | --- |
| `possible(P)` or `EF(P)` | Can some path reach P? |
| `always(P)` or `AG(P)` | Does P hold throughout every path? |
| `eventually(P)` or `AF(P)` | Must every path reach P? |
| `EG(P)` | Can P hold forever on some path? |
| `AX(P)` or `EX(P)` | Does P hold at every next step or at some next step? |
| `AU(P,Q)` or `EU(P,Q)` | Must every path, or can some path, reach Q with P holding at every earlier step? |

Use `Pack.Waiting[2]` to select the second case. `finished` covers the population and `finished[2]` covers one case. A participant can finish only where no ordinary commit, timer, commitment or exchange remains pending.

## Check the price of a late payment

In the [checkout flow](../../../../../examples/advanced/checkout.vow) the shop holds one item for 30 minutes. A matching payment can start shipping. Once the hold expires, the only successful next step sends a matching payment to review.

```sh
./vow prove --strict --verbose --out /tmp/checkout examples/advanced/checkout.vow
```

The flow admits `Hold` and `Paid`. Its five configurations cover [every price](limits.md#what-if-a-price-has-99999-possible-values) in the declared range. Add `accept Cart.Checkout.Pending` before the checks and run again. A pending notification can repeat while the hold stays open. With no fairness assumption, `eventually(finished)` now fails. Even the original check says nothing about when the bank will respond.

### What changes with two carts?

In [PairedCheckout](../../../../../examples/advanced/paired-checkout.vow), one case contains two carts. Suppose the first hold expires before either cart receives a payment. The second cart can take a payment while the first is still waiting for review.

```fox
  check always(Cart.Released implies AF(Cart.Review))
```

`AF` allows other steps before review. Replacing it with `AX` asks for review on the very next successful step. That stronger check fails because the second cart can act first. The [61 configurations](limits.md#what-if-a-price-has-99999-possible-values) cover both shared and distinct session keys.

```sh
./vow prove --strict --out /tmp/paired examples/advanced/paired-checkout.vow
```

## Include changes after a decision

[Flow edits](../../language/flows.md#can-someone-change-a-decision) are separate steps. Each participant keeps its own undo stack, up to 256 saved records. A reversible commit saves the previous record and an irreversible commit clears the stack. The checker refuses to mark a stage as finished while an exposed undo is available.

For journals, the [participant](../../../../../Fox/Flow/Participant.lean) keeps the amounts on live receipts in order. Receipt 1 is the newest live receipt in that revision. Equal amounts still have separate positions. The graph considers fresh, authorized submissions at the current revision. The host must map positions to actual receipt IDs and authenticate the actor. For a log that includes refusals, [replay the recorded submissions](../checks/replay.md#check-a-corrected-receipt). Use `Audit.replayJournal` for an accepted command log in Lean.

[Compare timed flows](shared.md) or [investigate a search that stopped](limits.md).
