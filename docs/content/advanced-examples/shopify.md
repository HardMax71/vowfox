---
title: Shopify cancellation while the warehouse is packing
sidebar:
  label: Shopify cancellation
  order: 2
---

A customer asks to cancel a $19.99 order. The warehouse has accepted the job. The carrier may already have the parcel. Can the shop refund the customer now?

[Shopify’s fulfillment guide](https://help.shopify.com/en/manual/fulfillment/fulfilling-orders/app-fulfillment#canceling-fulfillments) says the merchant must request cancellation and wait for the service’s response once the service accepts the job. This shop requires confirmation that the parcel stopped before it requests a refund.

## Which cancellation did the warehouse confirm?

The shop allows two attempts. If the warehouse declines the first one, the shop can ask again. Each attempt gets five minutes. A reply has to match both the order and the attempt.

| What happened | What the shop does |
| --- | --- |
| The carrier took the parcel while cancellation was pending. | Mark it shipped. Leave the refund to a separate returns process. |
| Nobody replied for five minutes and one millisecond. | Ask a person to investigate. Keep the payment intact. |
| A reply to the first attempt arrives during the second. | Refuse the old reply. Keep the second deadline. |
| The warehouse confirms the stop during the investigation. | Close the review and request one refund. |
| The warehouse declines twice. | Wait for shipment. Refuse a third cancellation. |
| The bank reports $10 of the $19.99. | Keep the refund open until the bank confirms the full amount. |

[Shipment cancellation](../playground.md?example=fulfillment "emit Desk.Investigate(order, attempt)")

## What if the confirmation is one millisecond late?

In [sample order D](../docs/verification/checks/recorded-cases.md#replay-a-cancellation), the stop confirmation arrives just after the deadline. The desk opens an investigation first. The confirmation then closes the investigation and requests a refund. The shop refuses a later confirmation from the reviewer.

Vowfox checks that the process requests at most one shipment, two stops and one refund per order. The host must deliver the timer. The example assumes one parcel per order and trusts the warehouse or reviewer to confirm where it is. The [sample orders](../../../examples/replay/fulfillment.jsonl) cover both outcomes, including a parcel that shipped before the stop took effect.
