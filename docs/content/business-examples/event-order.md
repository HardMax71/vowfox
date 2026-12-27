---
title: Which order of events counts?
sidebar:
  label: Invoices and loan offers
  order: 5
---

An invoice and a delivery can arrive in either order. Two loan offers can also arrive in either order, but the lender needs to know which one came last.

## Can accounts clear the invoice?

The accounts team receives an invoice before the goods arrive. The clerk puts the invoice on hold until someone records the delivery. If the goods arrive first, the team waits for the invoice. The clerk can clear the invoice once both records are in.

[Invoice clearance](../playground.md?example=invoices "on Invoice.Clear -> Cleared")

## Which offer can the customer accept?

A lender sends an offer on Monday and another on Tuesday. While both are open, the customer can accept only Tuesday’s offer. If the lender cancels it first, Monday’s offer becomes available again.

[Competing loan offers](../playground.md?example=loans "when id == first -> reject Superseded")

## What did people actually do?

The [sample logs](../docs/verification/checks/recorded-cases.md#compare-a-policy-with-a-log) include invoices that cleared early and customers who accepted the older offer. A disagreement is a reason to check the policy with the team. The clerk may have cleared an invoice too soon, or the log may be missing a delivery.
