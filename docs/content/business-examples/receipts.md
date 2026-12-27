---
title: Receipts and corrections
sidebar:
  order: 6
---

A shop owes a customer $24. The bank reports a payment of $12. Can the shop close the claim?

## When is a refund complete?

The shop requires one receipt for the approved account and the full $24. The claim stays open after the $12 report. The application must verify that the receipt came from the bank.

[Bank transfer](../playground.md?example=credit "matching account, amount")

The check reports **Partial coverage**. The example passes, but the shop hasn’t specified what should happen if the bank reports payment before approval. The [coverage report](../docs/verification/checks/results.md#what-does-partial-coverage-mean) shows which decisions are still open.

## How many copies does the printer still owe?

A printer accepts partial work. On an order of 12 copies, the press reports four copies and then three. Five remain. The operator corrects the first report to two copies. The second report still counts, so the press now owes seven.

[Print count correction](../playground.md?example=printing "by Press to 2 -> Printing")

## When can the team undo a decision?

In a draft budget, the team can [undo a reservation](../playground.md?example=budget) until it publishes the plan. After publication another team has the plan, so undo is no longer available. See [when to correct a record instead](../docs/language/receipts.md#undo-a-decision-or-correct-a-receipt).
