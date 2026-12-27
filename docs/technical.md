---
title: Technical guides
---

A shop requires a manager’s approval for refunds of $50 or more. An inspector passes a $50 return. The manager approves it twice. How can the shop make sure it requests just one payment?

[Follow one refund](language.md) from the returns desk to the payment request. The [example with repeated approval](language/contracts.md#can-this-case-happen) checks that particular sequence. The [one-payment proof](semantics/histories.md) covers every sequence the claim can follow. A [bank receipt](language/receipts.md#has-the-bank-paid) tells the shop whether the money actually moved.

## Find a business process

The [advanced examples](content/advanced-examples.md) cover Shopify cancellations, Stripe payments, Twilio delivery reports, GitHub approvals and Amazon S3 notifications. Each includes the full Fox file.

| Question | Write the rule | Check what happens |
| --- | --- | --- |
| Could a $50 refund bypass the manager? | [Set the approval limit](semantics.md) | [Read a counterexample](verification/results.md#when-a-rule-breaks-a-contract) |
| Who answers a customer when AI is unsure or silent? | [Handoff after five minutes](language/timers.md) | [Deadlines and progress](verification/progress.md) |
| Could a late reply trigger a refund for a parcel that shipped? | [Match the cancellation](language/timers.md#which-cancellation-did-the-warehouse-confirm) | [Replay the orders](verification/recorded-cases.md) |
| Can two orders use one packing bench? | [Link a sale to packing](language/flows.md) | [Check two purchases](verification/flows.md) |
| Can a supervisor release an old drawing after an amendment? | [Check the revision](language/decisions.md) | [Drawing revisions](content/playground.md?example=manufacturing) |
| Does a regular order worth 100.00 qualify for priority shipping? | [Write a pricing policy](language/values.md) | [Check the exact threshold](semantics.md#why-a-decimal-threshold-is-exact) |
| Can one reviewer supply both votes? | [Track distinct voters](language/collections.md#can-one-reviewer-vote-twice) | [Proposal votes](content/playground.md?example=approvals) |
| Can the press correct a count without losing later work? | [Keep a receipt journal](language/receipts.md#correct-one-entry-in-a-journal) | [Receipt history](content/playground.md?example=printing) |

## Work with your own files

[Install Vowfox](verification.md) to keep your rules and logs on your machine. [Check a process](verification/commands.md), [compare it with a log](verification/replay.md) or [investigate a flow that hit a search limit](verification/limits.md).

To use the decision in an application, [generate a Lean library](verification/generate.md) and [connect it to your service](verification/service.md). See [how Lean compares the code with the rules](semantics/code.md).

## Follow the proof

Start with [the refund comparison](semantics.md). Then see how the compiler checks [every decision](semantics/decisions.md), [a whole history](semantics/histories.md) and [many cases sharing one agent](semantics/cutoffs.md). The [certificate guide](verification/certificates.md) points to the Lean theorem for each claim.
