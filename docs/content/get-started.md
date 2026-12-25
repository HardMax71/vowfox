# Getting started

The shop's policy says a manager must approve refunds of $50 or more. The returns desk automatically approves refunds up to and including $50. At exactly $50 the desk skips a required approval.

Vowfox finds cases like this before you put a rule into use. You write the rule and the requirement separately in a Fox file. Vowfox checks where they disagree and gives you a case you can take back to the returns desk.

## Does a $50 refund need approval?

The item passed inspection. Here's what the shop expects and what the desk would actually do.

| Refund | Shop policy | Returns desk |
| --- | --- | --- |
| $49.99 | Approve automatically | Approve automatically |
| $50.00 | Ask a manager | Approve automatically |
| $50.01 | Ask a manager | Ask a manager |

Changing "up to and including $50" to "below $50" fixes the rule. The other two refunds get the same treatment either way. You could test both and miss the mistake.

## Try it

[Open the faulty rule](playground.md?bug=limit). The check runs as soon as the page opens. The file measures money in cents. Look for `amount = 5000` in the input.

The shop expects `Review`. The desk chose `Auto`. Choose **Go to line 9** and remove the equals sign from `<=`. Leave the contracts alone. The fixed rule reads as follows.

```fox
  start Desk.Request(amount) {
    when amount < 5000 -> Auto
    else -> Review
  }
```

Choose **Check**. The rule now covers all three routes. Two describe how the desk handles a second request after it has already made its decision. Both refuse it.

Try lowering the shop’s limit to $40. Change the two contracts first, leave the rule at $50 and check again. Which refunds would skip review? Change the rule to match the new policy and rerun the check.

The [short file](../../examples/limit.vow) stops at the decision. In [Refund approval](playground.md?example=refund), each claim has its own limit. An inspector checks the item, a manager can refuse the refund, and the shop can request payment only once. To follow the money further, see [how a bank receipt changes the answer](business-examples.md#receipts-and-corrections).

Use sample data in the playground. For private rules, [run Vowfox locally](../../docs/verification.md#install-vowfox).

## What else can I check?

Try [a late AI answer](business-examples.md#who-answers-when-the-ai-goes-quiet) or [a reviewer who votes twice](business-examples.md#approvals-and-duplicate-requests) in the playground.

Some questions need several cases. Can two orders use [one packing bench](../../docs/verification.md#what-does-a-flow-check-cover) at the same time? When a support ticket times out, can [another ticket use the same agent](business-examples.md#who-gets-the-agent-next)? Run these examples locally with the compiler.

You can also compare a proposed rule with past decisions. In the [shipping records](../../docs/verification.md#replay-recorded-work), the store gets two payment notifications for each order. One order has two distinct payment events. The other has a single event delivered twice.

<span id="build-from-source"></span>
To work on your own process, [write a Fox rule](../../docs/language.md) or [build the compiler from source](../../docs/verification.md#build-from-source). The [technical guide](../../docs/semantics.md) works through the refund check in detail.
