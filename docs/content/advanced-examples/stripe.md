---
title: Stripe Checkout and the last item in stock
sidebar:
  label: Stripe Checkout
  order: 3
---

A shopper reserves the last $49 jacket and finishes Checkout. The bank is still processing the payment. Another customer wants the jacket. How long should the shop hold it?

[Stripe’s fulfillment guide](https://docs.stripe.com/checkout/fulfillment) explains why a delayed payment can succeed after Checkout completes. Several calls can also arrive for the same session. [Stripe webhooks](https://docs.stripe.com/webhooks#event-ordering) can arrive out of order.

## When does the jacket go back on sale?

This shop holds one item for 30 minutes from the reservation. It checks the session and the amount before accepting a payment. A pending update at minute 29 leaves one minute on the clock.

| What the shop receives | What it requests |
| --- | --- |
| Confirmation of $49 at exactly 30 minutes | Ship the jacket once. |
| The first confirmation arrives one millisecond past the deadline | Release the jacket first. Ask the desk to reconcile the payment. |
| A failed payment while the jacket is on hold | Release the jacket immediately. |
| Another copy of a payment already sent for review | Leave the existing review alone. |

[Checkout and the stock hold](../playground.md?example=stripe "-> Review emit Desk.Reconcile")

## What does the check cover?

The file checks that each session can request at most one shipment, one release and one review. It includes a late payment without a prior timer wake-up. The shop processes the overdue timer before the payment.

The [checkout flow](../docs/verification/flow-checks/flows.md#check-the-price-of-a-late-payment) follows a hold through payment or expiry for all 99,999 prices. It also shows how repeated pending notifications can keep a case open.

The application creates the hold before processing notifications. It checks the Checkout Session’s payment status. A completed checkout with payment still processing maps to `Pending`. A confirmed payment maps to `Paid`. Stripe’s `checkout.session.async_payment_failed` event maps to `Failed`.

The time that counts here is when the shop handles the update. The host must process one decision at a time for the same session and wake expired holds. [Saving the decision and its requests together](../docs/verification/generated-code/service.md) matters when two workers handle the same payment.

This shop sells in US dollars. The model leaves inventory across different sessions and the choice between a replacement and a refund to the shop.
