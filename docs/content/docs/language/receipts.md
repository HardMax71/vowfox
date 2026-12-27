---
title: Commitments, undo and corrections
sidebar:
  label: Commitments and corrections
  order: 7
---

A shop owes a customer $24. The bank reports a payment of $12. Should the shop reduce the balance or refuse the receipt? This agreement requires a single payment for the full amount.

## Has the bank paid?

A payment request records what the application should send. An acknowledgement tells you that the request reached its destination. In [Credit](../../../../examples/credit.vow), only a matching receipt from the bank clears the debt.

When the desk approves the transfer, it requests payment and saves the account and amount in `Due`. A partial receipt gives `WrongPayment` and leaves the full debt open.

```fox
commitment Reimburse {
  issue on Desk.Approve
  keep account, amount
  pending Due
  settle on Bank.Paid into Paid
}
```

The approved account and amount must survive while payment is due. A receipt for 1,200 cents cannot settle a debt of 2,400. The application must authenticate the bank.

[Delivery](../../../../examples/delivery.vow) uses the time on the receipt to decide whether an order arrived on time. A timely delivery can be reported after escalation. An inclusive deadline allows equality. If the courier stops the delivery, the process owes a refund until the ledger confirms it. That new obligation is compensation.

## Undo a decision or correct a receipt?

In [Budget](../../../../examples/budget.vow) a reservation changes a draft. The owner can undo it until publication.

```fox
undo {
  reversible in Draft on Owner.Reserve
}
```

A reversible commit saves the previous record and must emit no work. It must preserve outstanding duties and timer activation. Undo restores the latest saved record. A refusal leaves the stack alone. An irreversible commit clears it. An empty stack gives `NothingToUndo`.

## Correct one entry in a journal

In [Printing](../../../../examples/printing.vow) the press has a job for twelve copies. A mistake in the first count should leave the second count intact.

The press reports the number **left**. Each accepted count creates a receipt for the difference. Here the press first reported eight left, then five. The correction changes the credit on receipt `a` from four to two.

```fox
journal Produce by Entry {
  amend by Desk
  correct by Press
  reverse by Press
}
```

The first four commands in `history Recount` show how the balance changes.

```fox
  "open" at 0 Desk.Start(job = "A", total = 12) -> Printing(job = "A", total = 12, left = 12)
  "a" at 1 Press.Count(job = "A", left = 8) -> Printing(job = "A", total = 12, left = 8)
  "b" at 2 Press.Count(job = "A", left = 5) -> Printing(job = "A", total = 12, left = 5)
  "fix" at 3 correct "a" by Press to 2 -> Printing(job = "A", total = 12, left = 7)
```

[Receipt correction](../../playground.md?example=printing "by Press to 2 -> Printing")

That leaves seven copies to print. The second receipt still accounts for three.

A `journal` names the commitment, the entry key and who can amend a total, correct a receipt or reverse a receipt. A `history` supplies command IDs and expected revisions. Only accepted posts consume an ID and increment the revision. Reusing an accepted ID gives `Duplicate` for the same command or `ConflictingId` for a different one. While work is pending, the remaining quantity plus current receipt credits must equal the total.

Use one journal per process. Undo cannot be combined with a journal or an exchange.

You can also [check a flow that allows corrections](flows.md#can-someone-change-a-decision).
