---
title: Approvals and duplicate requests
sidebar:
  label: Approvals and duplicates
  order: 7
---

A proposal needs two votes from a list of three people. The first vote records the voter and leaves the proposal open. If the first reviewer clicks twice, the proposal still has one vote. If they withdraw it, the count goes back to zero. The proposal passes when two different people on the list have voted for it.

[Two eligible reviewers](../playground.md?example=approvals "when contains(state.votes, who)")

## Is this the same invoice?

Two invoices can have the same amount. The [invoice example](../playground.md?example=billing) checks the invoice ID. Two deliveries of the same invoice produce one entry. A second ID for the same amount gets its own entry. The example stores two IDs, so it refuses a third invoice. The sample bills both cost 100. The contracts require the ledger to record the actual amount for every bill.

## Which drawing did the supervisor approve?

An engineer updates a drawing while a supervisor still has the old revision open. Before [queuing the job](../playground.md?example=manufacturing), the factory checks the revision as well as the drawing number.
