---
title: Getting started
---

The shop's policy says a manager must approve refunds of $50 or more. The returns desk automatically approves refunds up to and including $50. At exactly $50 the desk skips a required approval.

Vowfox finds cases like this before you put a rule into use. You write the rule and the requirement separately in a Fox file. Vowfox checks where they disagree and gives you a case you can take back to the returns desk.

## Does a $50 refund need approval?

The item passed inspection. Here's what the shop expects and what the desk would actually do.

| Refund | Shop policy | Returns desk |
| --- | --- | --- |
| $49.99 | Approve automatically | Approve automatically |
| $50.00 | Ask a manager | Approve automatically |
| $50.01 | Ask a manager | Ask a manager |

The [corrected rule](playground.md?example=limit) approves refunds below $50 automatically. The other two refunds get the same treatment either way. You could test both and miss the mistake.

## Try it

Both versions are ready to run. Choose **Check** to see how the desk handles a $50 refund. The file measures money in cents, so $50 appears as `5000`.

[Refund limit](playground.md?bug=limit "when amount < 5000")

With **Auto**, the desk skips the manager at exactly $50. With **Review**, the desk asks for approval. All three routes then pass, including the two that refuse repeated requests.

The [short file](../../examples/limit.vow) stops at the decision. In [Refund approval](playground.md?example=refund), each claim has its own limit. An inspector checks the item, a manager can refuse the refund, and the shop can request payment only once. To follow the money further, see [how a bank receipt changes the answer](business-examples/receipts.md).

Use sample data in the playground. For private rules, [run Vowfox locally](docs/verification/checks/index.md#install-vowfox).

## What else can I check?

The [simple examples](business-examples/index.md) include [a late AI answer](business-examples/handoff.md) and [a reviewer who votes twice](business-examples/approvals.md).

The [advanced examples](advanced-examples/index.md) follow decisions across services. What if a [Stripe payment clears after the shop releases the stock](advanced-examples/stripe.md)? Can a [Shopify order still ship after a cancellation request](advanced-examples/shopify.md)?

Some questions need several cases. Can two orders use [one packing bench](docs/verification/flow-checks/flows.md#what-does-a-flow-check-cover) at the same time? When a support ticket times out, can [another ticket use the same agent](business-examples/shared-agent.md)? Run these examples locally with the compiler.

You can also compare a proposed rule with past decisions. In the [shipping records](docs/verification/checks/replay.md#replay-recorded-work), the store gets two payment notifications for each order. One order has two distinct payment events. The other has a single event delivered twice.

<span id="build-from-source"></span>
To work on your own process, [write a Fox rule](docs/language/index.md) or [build the compiler from source](docs/verification/checks/index.md#build-from-source). The [technical guides](docs/technical.md) group examples by business question and explain [how the refund check works](docs/semantics/index.md).
