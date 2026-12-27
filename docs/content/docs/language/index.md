---
title: Write a process
sidebar:
  label: Cases and events
  order: 1
---

A manager approves a refund before the inspector has seen the item. Should the shop pay, save the approval for later or refuse it?

In the [refund process](../../../../examples/refund.vow), the shop refuses. The claim stays open. If the inspector later sends the claim for review, the manager must approve it again.

One case is one refund claim. When the returns desk opens it, the shop saves the amount and the approval limit in cents. The inspector can fail the item, which ends the claim, or pass it. At or above the limit, a manager must approve the claim after it passes inspection.

| What arrives | What the shop saves | Work it requests |
| --- | --- | --- |
| The desk opens a $50 claim with a $50 limit. | `Pending(5000, 5000)` | None |
| A manager approves before inspection. | Still `Pending(5000, 5000)` | None. The shop refuses the approval. |
| The item passes inspection. | `Review(5000)` | None |
| The manager approves again. | `Requested` | `Refunds.Pay(5000)` |
| The manager repeats the approval. | Still `Requested` | None. The shop refuses the duplicate. |

The claim ends when the shop requests payment or declines the refund. To wait for the bank to confirm payment, [track the outstanding transfer](receipts.md#has-the-bank-paid).

## What does one case remember?

The opening rule names the incoming event on the left of `->` and the record to save on the right.

```fox
start Desk.Open(amount, limit) -> Pending(amount, limit)
```

A claim starts without a saved record. The desk supplies the amount and the shop's limit. The process saves both. Tomorrow's change to the shop limit won't change this claim.

| Declaration | What it tells you |
| --- | --- |
| `module Shop.Returns` | Which process the file defines. |
| `key Claim` | How the application identifies one claim. |
| `source Desk = Open(amount: Cents, limit: Cents)` | Which facts the desk can supply. |
| `sink Refunds = Pay(amount: Cents)` | Which work the shop can request. |
| `process Refund by Claim` | Which key the application uses to find the case. |
| `state Pending(amount: Cents, limit: Cents) \| Review(amount: Cents) \| Requested \| Declined` | Which records the application can save. |

The application supplies the routing key separately. If a reply also carries an order number, check it against the saved number. In [Support](../../../../examples/support.vow), `fixed ticket: Ticket` copies the ticket from every opening event into every saved state. Omit it from state declarations, state patterns and destinations. Include it in concrete expected records and in requests that need it.

## File and naming rules

Use one UTF-8 file per module, library or flow. Write `//` for a comment through the end of the line. Names are case-sensitive. Use ASCII letters followed by letters or digits. Start module segments, types, states, ports, message names, refusal reasons and property names with a capital letter. Start fields and local bindings with a lower-case letter. They may also contain underscores. For example, `orderId` and `order_id` are distinct fields. The [grammar](../../../../Fox/Syntax/Fox.g4) lists the reserved words.

Keep names unique within each group of types, ports, states and properties. Contracts, invariants, examples, covers, histories, exchanges, progress claims, commitments and compensation names share the property names. Several handlers can refuse for the same reason.

## Try another claim

The file includes the approvals in the table above. The first approval comes too early, the second requests payment and the third is a duplicate. Only one payment request leaves the shop.

[Refund approval](../../playground.md?example=refund "example RepeatedApproval")

[Choose field types](values.md), [write an event handler](decisions.md) or [write a contract](contracts.md) to say which result you expect. You can also [check the file locally](../verification/checks/commands.md).

## What can I use in this alpha?

The [grammar](../../../../Fox/Syntax/Fox.g4) describes the syntax. Collections cannot be nested, fixed or passed as policy parameters. Public message shapes must stay stable during a [state or field rename](../verification/generated-code/migrate.md#rename-a-live-state).

See [what the compiler recovers from generated code](../verification/generated-code/generate.md#compare-recovered-rules) before editing a generated library.
