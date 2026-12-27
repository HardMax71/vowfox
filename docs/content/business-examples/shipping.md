---
title: Can two payment notifications trigger two shipments?
sidebar:
  label: Payment notifications
  order: 4
---

A customer pays for one order. The store receives the same payment notification twice. The warehouse should get one request to ship the parcel.

## What if the store gets two payment notifications?

The store remembers whether it has already asked the warehouse to ship this order. The first payment starts the order and requests shipment. The next payment for that order gets `AlreadyRequested`.

[Shipping a paid order](../playground.md?example=orders "emit Warehouse.Ship(order)")

The check counts requests for each order. The [shipping records](../docs/verification/checks/replay.md#replay-recorded-work) show how to tell a repeated delivery of the same event from two separate events about the same order.

## Can we refund an order while the warehouse is packing it?

<span id="when-can-the-shop-request-a-refund"></span>

This file stops at the shipping request. In the [Shopify cancellation example](../advanced-examples/shopify.md), the shop waits for confirmation that the parcel stopped before requesting a refund. In the [Stripe Checkout example](../advanced-examples/stripe.md), the shop has to decide whether it still has stock when the payment clears.
