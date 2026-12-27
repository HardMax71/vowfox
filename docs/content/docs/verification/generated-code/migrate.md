---
title: Migrate open cases
sidebar:
  order: 4
---

The [order desk](../../../../../examples/upgrade/before.vow) sends a job to a queue. The worker has five minutes to finish before the desk cancels it. The team wants to call the waiting stage `Submitted`. A job that has already waited four minutes should still have one minute left. Sending it again would create a second job.

## Rename a live state

```sh
./vow migrate examples/upgrade/before.vow examples/upgrade/map.vow examples/upgrade/after.vow
```

The [map](../../../../../examples/upgrade/map.vow) changes `Waiting` to `Submitted`. Omitted states keep their names. Both processes must pass their checks. After resolving imports, the declarations, fields, rules, deadlines and annotations must match under a one-to-one rename. A field can change names if its value, type and position stay the same.

## Rename a field as well

The [pricing process](../../../../../examples/rates/before.vow) saves a shipping lane and a price when the cart submits an order. A new release calls the lane a service. Existing quotes must keep the original price and delivery choice.

```sh
./vow migrate examples/rates/before.vow examples/rates/upgrade.vow examples/rates/after.vow
```

The [pricing map](../../../../../examples/rates/upgrade.vow) renames `Priced(lane, price)` to `Quoted(service = lane, price)`. An explicit payload map copies every field once in declaration order. Rename shared fields consistently across states. The checker rejects a change to the threshold, choice order, price scale or public message shape.

## Update saved records

Apply the reported rename to the current record and saved records together. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. The [Lean transport](../../../../../Fox/Migration.lean) proves that an inverse rename restores the saved data. The command checks compatibility and leaves storage untouched.
