---
title: Linked processes and shared resources
sidebar:
  label: Links and shared resources
  order: 8
---

One purchase starts two jobs. The [store](../../../examples/dispatch/sale.fox) confirms the sale and sends the parcel number to [packing](../../../examples/dispatch/pack.fox). The parcel occupies the only bench until the warehouse reports that the same parcel is packed. Packing then requests collection and frees the bench. The model ends there, before the carrier arrives.

## Can two orders use one bench?

The [dispatch flow](../../../examples/dispatch/flow.fox) connects a sale to a packing job. Its participants share a parcel type.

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

One purchase can put an order on the bench. Can a second purchase do the same before the first parcel leaves? Change the capacity to two and run `./vowfox check examples/dispatch/flow.fox`. The last assertion fails. Read the two purchases in the report.

Each alias has its own record. A link delivers matching fields to the next participant in the same case. Internal requests run in order before the batch completes. Unlinked requests leave the flow as work. `accept` admits every supported typed payload. An `offer` fixes a specific payload.

Use `avoid` to forbid a combination of stages within one case. A `capacity` counts all matching participants across all cases at the end of a batch. If an ordinary request would exceed the limit, the host refuses the whole batch. If a timer would exceed it, verification fails. The timer has to run.

An assertion starts with one fresh case unless you specify a population. `possible` needs a path to the condition. `always` requires it throughout every path. Read [how flow assertions are checked](../verification/flow-checks/flows.md#what-does-a-flow-check-cover) before interpreting `eventually`.

## Which tickets share an agent?

A help desk can have the same constraint. Two tickets can arrive together, but one AI agent can draft only one reply at a time.

In [Shared](../../../examples/shared.fox), each case has two participants, A and B. Both use the same retry rules. A single limit covers both participants in every case.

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

Declare the edits that a person can make during the flow. In [Reservations](../../../examples/reservations.fox) a planner can undo a reservation until publication. The budget can always be published. Someone who keeps reserving and undoing can leave the plan in draft forever.

```fox
  accept Plan.Owner.Publish
  accept Plan.undo

  check always(possible(finished))
  check EG(not finished)
```

In [Recount](../../../examples/recount.fox) a print job starts with four copies. The press reports two left, then tries to finish with three left. Only a correction can make those numbers agree.

```fox
  offer Run.correct(1)
  accept Run.reverse
```

The correction replaces the amount on one live receipt with one copy. Try removing that line and run `./vowfox check examples/recount.fox`. The job can no longer finish. Reversing the original count leaves four copies outstanding.

Use `accept Run.amend` for any new total in the declared range, or `offer Run.amend(5)` for a particular total. Similarly, `accept Run.correct` tries every replacement amount for each live receipt. A journal names the actor allowed to make each edit. The flow considers only the edits you expose.

## Can a flow use another flow?

A publisher releases a text and its images. Each of them needs an editor's signature and then a legal one. [Publication](../../../examples/review/flow.fox) already describes those two reviews. [Release](../../../examples/review/release.fox) uses it twice and sends the images to the editor once legal has signed the text.

```fox
flow Release {
  use Publication as Text
  use Publication as Images

  link Text.Legal.Approval.Signed -> Images.Editorial.Desk.Submit

  check possible(finished)
  check always(Images.Legal.Signed implies Text.Editorial.Signed)
}
```

Only a process takes `finish`. A flow is used without it, because its own processes already say where they end. Keep the inner flow in the same folder.

`Text.Legal` is the legal review of the text, and `Images.Legal` is a separate review with its own record. Links, limits and forbidden combinations inside an inner flow apply to each use on its own. For one limit across both, declare a `capacity` in the outer flow and name the stages in full, such as `Text.Legal.Pending | Images.Legal.Pending`. One case of Release has exactly one text and one set of images.

The link also keeps the check small. Release has 6 configurations, and without the link it would have 25. Four publications that don't depend on each other have 1,876, and a fifth goes over [the limit of 2,000](../verification/flow-checks/limits.md#count-states-inputs-and-steps).

Whatever Publication accepts stays open in Release until you link something to it. Here the link takes over `Images.Editorial.Desk.Submit`, so nobody else can submit the images. Run `./vowfox check examples/review/release.fox` to see what's still open:

```text
  Text is the flow Publication. Open inputs: accept Text.Editorial.Desk.Submit, accept Text.Editorial.Reviewer.Sign, accept Text.Legal.Reviewer.Sign
  Images is the flow Publication. Open inputs: accept Images.Editorial.Reviewer.Sign, accept Images.Legal.Reviewer.Sign
  Not carried over from Publication: possible (Legal.Pending), possible (finished)
```

You can only link to an input that the inner flow accepts. The outer flow can't write an `offer` for it yet, so put a fixed payload into the inner file.

The last line lists the inner checks that Release doesn't repeat. A plain `always` about stages, such as `always(Legal.Signed implies Editorial.Signed)`, is checked again for every use. A `possible` or an `eventually` isn't, because a link outside can change which paths exist. A check that mentions `finished` or `deadlock` isn't either, since those words would now mean the whole release. Write the ones you need in the outer flow.

Use `check --verbose` to inspect each alias. In the source build after v0.3.1, `innerFlows[].carriedChecks` in the JSON report lists the assertions checked in the parent. `notCarriedOver` lists those left behind. Wrapping a single local safety assertion in parentheses preserves it. A disjunction involving that assertion is a different claim. Recheck and reprove existing parent flows that use parenthesised child checks.

[Run the dispatch checks](../verification/flow-checks/flows.md) or [read a trace of a shared agent timing out](../verification/flow-checks/shared.md#read-a-timed-failure).
