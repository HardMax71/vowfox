---
title: Linked processes and shared resources
sidebar:
  label: Links and shared resources
  order: 8
---

One purchase starts two jobs. The [store](../../../../examples/dispatch/sale.vow) confirms the sale and sends the parcel number to [packing](../../../../examples/dispatch/pack.vow). The parcel occupies the only bench until the warehouse reports that the same parcel is packed. Packing then requests collection and frees the bench. The model ends there, before the carrier arrives.

## Can two orders use one bench?

The [dispatch flow](../../../../examples/dispatch/flow.vow) connects a sale to a packing job. Its participants share a parcel type.

One case represents one parcel. `Sale` and `Pack` are the two participants in that case. The link starts packing as part of the purchase, so the store cannot confirm a second purchase while the bench is full.

```fox
flow Dispatch {
  use Shipping.Sale as Sale finish Confirmed
  use Shipping.Pack as Pack finish Ready

  link Sale.Packing.Prepare -> Pack.Warehouse.Prepare
  capacity Bench 1 when Pack.Waiting

  accept Sale.Store.Purchase
  accept Pack.Warehouse.Packed

  check possible(Pack.Waiting)
  check always(Pack.Ready implies Sale.Confirmed)
  check eventually(finished)
  check 2 cases always(not (Pack.Waiting[1] and Pack.Waiting[2]))
}
```

One purchase can put an order on the bench. Can a second purchase do the same before the first parcel leaves? Change the capacity to two and run `./vow check examples/dispatch/flow.vow`. The last assertion fails. Read the two purchases in the report.

Each alias has its own record. A link delivers matching fields to the next participant in the same case. Internal requests run in order before the batch completes. Unlinked requests leave the flow as work. `accept` admits every supported typed payload. An `offer` fixes a specific payload.

Use `avoid` to forbid a combination of stages within one case. A `capacity` counts all matching participants across all cases at the end of a batch. If an ordinary request would exceed the limit, the host refuses the whole batch. If a timer would exceed it, verification fails. The timer has to run.

An assertion starts with one fresh case unless you specify a population. `possible` needs a path to the condition. `always` requires it throughout every path. Read [how flow assertions are checked](../verification/flow-checks/flows.md#what-does-a-flow-check-cover) before interpreting `eventually`.

## Which tickets share an agent?

A help desk can have the same constraint. Two tickets can arrive together, but one AI agent can draft only one reply at a time.

In [Shared](../../../../examples/shared.vow), each case has two participants, A and B. Both use the same retry rules. A single limit covers both participants in every case.

```fox
  capacity Agent 1 when A.Trying | B.Trying

  offer A.Customer.Ask(ticket = "a")
  offer B.Customer.Ask(ticket = "b")

  check 2 cases always(not (A.Trying[1] and B.Trying[2]))
  check 2 cases possible(A.Queued[1] and B.Trying[2])
```

In `B.Trying[2]`, B names the participant and `[2]` selects the second case. Indices start at one. Both offers are available in either case. The first check asks whether the two named participants can ever hold the agent together. The second asks whether B can hold it while A waits for a person.

The flow offers no answers or failure reports from the agent. Only a timeout can move A into the human queue here. See [what changes when the agent reports a failure](../verification/flow-checks/shared.md#what-if-many-cases-share-an-agent).

## Can someone change a decision?

Declare the edits that a person can make during the flow. In [Reservations](../../../../examples/reservations.vow) a planner can undo a reservation until publication. The budget can always be published. Someone who keeps reserving and undoing can leave the plan in draft forever.

```fox
  accept Plan.Owner.Publish
  accept Plan.undo

  check always(possible(finished))
  check EG(not finished)
```

In [Recount](../../../../examples/recount.vow) a print job starts with four copies. The press reports two left, then tries to finish with three left. Only a correction can make those numbers agree.

```fox
  offer Run.correct(1)
  accept Run.reverse
```

The correction replaces the amount on one live receipt with one copy. Try removing that line and run `./vow check examples/recount.vow`. The job can no longer finish. Reversing the original count leaves four copies outstanding.

Use `accept Run.amend` for any new total in the declared range, or `offer Run.amend(5)` for a particular total. Similarly, `accept Run.correct` tries every replacement amount for each live receipt. A journal names the actor allowed to make each edit. The flow considers only the edits you expose.

[Run the dispatch checks](../verification/flow-checks/flows.md) or [read a trace of a shared agent timing out](../verification/flow-checks/shared.md#read-a-timed-failure).
