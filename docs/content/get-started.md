# Getting started

The shop's policy says a manager must approve refunds of $50 or more. The returns desk automatically pays refunds up to and including $50. At exactly $50 the desk skips a required approval.

Vowfox finds cases like this before you put a rule into use. You write the rule and the requirement separately in a Fox file. Vowfox checks where they disagree and gives you a case you can take back to the returns desk.

## Does a $50 refund need approval?

The item passed inspection. Here's what the shop expects and what the desk would actually do.

| Refund | Shop policy | Returns desk |
| --- | --- | --- |
| $49.99 | Request payment | Request payment |
| $50.00 | Ask a manager | Request payment |
| $50.01 | Ask a manager | Ask a manager |

Changing "up to and including $50" to "below $50" fixes the rule. The other two refunds get the same treatment either way. You could test both and miss the mistake.

## Try it

[Open the faulty rule in the playground](playground.md?bug=refunds). The check runs as soon as the page opens. It sends no money.

Read `expected` and `found` together. The shop requires a review. The desk would request payment. Choose **Go to line 16** to see the condition that caused the disagreement.

Why does the result say one cent? The shop can set a different limit for each claim. Any refund equal to its limit exposes the mistake. One cent is the smallest amount the file allows.

Choose Reset, then Check. The original rule now sends every refund at or above the limit to a manager. The file also asks whether approving the same claim twice could request a second payment.

A passing check covers the requirements in the file. The refund example ends when the shop requests payment. If you also need to know when to close the debt, see [how a bank receipt changes the answer](business-examples.md#receipts-and-corrections).

Use sample data in the playground. For private rules, [run Vowfox locally](../../docs/verification.md#install-vowfox).

## What else can I check?

Try [a late AI answer](business-examples.md#who-answers-when-the-ai-goes-quiet) or [a reviewer who votes twice](business-examples.md#approvals-and-duplicate-requests) in the playground.

Some questions need several cases. Can two orders use [one packing bench](../../docs/verification.md#what-does-a-flow-check-cover) at the same time? When a support ticket times out, can [another ticket use the same agent](business-examples.md#who-gets-the-agent-next)? Run these examples locally with the compiler.

You can also compare a proposed rule with past decisions. In the [shipping records](../../docs/verification.md#replay-recorded-work), the store gets two payment notifications for each order. One order has two distinct payment events. The other has a single event delivered twice.

<span id="build-from-source"></span>
To work on your own process, [write a Fox rule](../../docs/language.md) or [build the compiler from source](../../docs/verification.md#build-from-source). The [technical guide](../../docs/semantics.md) works through the refund check in detail.
