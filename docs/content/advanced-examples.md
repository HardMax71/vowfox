---
title: Advanced examples
---

A warehouse confirms a cancellation while someone at the help desk is investigating it. A payment clears just after the shop releases the last item. Which request should the shop send next?

Each playground contains a complete Fox file. **Check** runs the rules against the requirements in that file. The examples use sample data and never call the services.

| Process | What can go wrong? |
| --- | --- |
| [Shopify cancellation](advanced-examples/shopify.md) | A late answer to the first cancellation could trigger a refund during the second attempt. |
| [Stripe Checkout](advanced-examples/stripe.md) | Payment clears after the shop has released the last item for sale. |
| [Twilio delivery reports](advanced-examples/twilio.md) | A delayed text receipt could prompt an unnecessary email. |
| [GitHub merge checks](advanced-examples/github.md) | A bot could merge a new change using an approval for the previous one. |
| [Amazon S3 thumbnails](advanced-examples/s3.md) | An old upload or a slow worker could bring back a deleted photo. |

Each guide links to the provider’s documentation and explains the choices the example makes. You can also [run the checks and save the Lean proof](../../docs/verification/commands.md#run-a-check) on your own machine.
