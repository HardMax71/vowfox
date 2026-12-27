---
title: Investigate disagreements in a log
sidebar:
  label: Investigate disagreements
  order: 5
---

A customer cancels a paid order. The warehouse may have shipped it already. The shop must wait for confirmation that the parcel stopped before asking the bank for a refund. Which response belongs to this cancellation attempt?

## Replay a cancellation

The [fulfillment process](../../../../../examples/replay/fulfillment.vow) models one parcel and one payment per order. It assumes the warehouse accepts the shipment request immediately. [Shopify distinguishes two cases](https://help.shopify.com/en/manual/fulfillment/fulfilling-orders/app-fulfillment#canceling-fulfillments). A merchant can cancel directly before acceptance. This example starts with the second case, where the warehouse must respond to a cancellation request.

The [event map](../../../../../examples/replay/fulfillment.json) reads the shop's decisions from [nine synthetic orders](../../../../../examples/replay/fulfillment.jsonl). Each order records the exact warehouse, review and payment requests. The shop allows two cancellation attempts and gives each five minutes. These limits and the full refund rule belong to this example.

```sh
./vow replay --strict --out /tmp/fulfillment examples/replay/fulfillment.vow \
  examples/replay/fulfillment.json examples/replay/fulfillment.jsonl
./vow check --strict /tmp/fulfillment/Orders_Fulfillment.replay.vow
```

Expect nine matches, two duplicate deliveries and no exclusions.

| Order | What to look for |
| --- | --- |
| A | A repeated payment requests no extra shipment. The parcel ships before the stop confirmation arrives. |
| B | A person confirms the stop. A duplicate confirmation requests no extra refund. The bank must confirm the full $19.99. |
| C | The first attempt's reply arrives during the second. The correct reply arrives exactly five minutes after the retry, so no review is due. |
| D | The warehouse confirms the stop one millisecond past the deadline. The turn requests `Desk.Investigate`, `Desk.Close`, then `Payments.Refund`. |
| E | A stale refusal leaves the second timer running. The shop refuses a reviewer's confirmation for the previous attempt. |
| F | After two refusals the shop declines another cancellation and accepts shipment. |
| G | Shipment closes an open review. A later confirmation cannot trigger a refund. |
| H | An ordinary order ships without a cancellation. |
| I | Two stale replies arrive while a person reviews the second attempt. Only the current refusal closes the review. The parcel ships without a refund. |

Add [`--coverage --exact`](replay.md#which-branches-did-the-log-exercise) to the replay command. Orders A through H cover 19 of 27 explicit branches. Order I adds three more. The five remaining branches refuse a shipping or payment confirmation for the wrong order. The mapping checks `order` against the case key before the handler runs, so a wrong-order event fails that check first.

Test the handler directly with a parcel for another order. The decision should be `reject WrongOrder`, with no new work.

```sh
lake exe vow decide --explain examples/replay/fulfillment.vow --input - <<'JSON'
{
  "state":"Review",
  "fields":{"order":"I","amount":"42.00","attempt":2},
  "event":{"port":"Depot.Shipped","fields":{"order":"X"}}
}
JSON
```

[Shopify documents that webhooks can arrive out of order](https://shopify.dev/docs/apps/build/webhooks). A delivery ID identifies a transport retry. The pair `(order, attempt)` identifies a cancellation and its review across distinct messages. The integration must supply that pair and authenticate the sender. The process assumes a stop confirmation is accurate. It cannot settle conflicting evidence about where the parcel is.

The `StopWaiting` claim assumes the host delivers timers. It guarantees a way out of `Cancelling` even if the warehouse stays silent. The order can still wait indefinitely in `Review` or `Refunding` if nobody responds.

In a copy of the log, change only the amount on B's `Payments.Refund` request from `19.99` to `10.00`. Replay should flag that order even though the state is still `Refunding`. Keep the two decimal places. The exported examples use integer cents.

To check the exported examples in Lean, run `./vow prove --strict --out /tmp/fulfillment/proof /tmp/fulfillment/Orders_Fulfillment.replay.vow`. The examples contain the decisions after replay has removed duplicate deliveries. The proof covers those decisions. The JSON importer and the accuracy of the original log remain outside the proof.

## Compare a policy with a log

In accounts payable, a clerk needs both a goods receipt and an invoice line before clearing the invoice. In lending, a customer with two open offers may accept only the newer one. Cancelling the newer offer makes the older one available again.

Both of these commands return status 1. Each log records some decisions that the proposed policy refuses. The counts come from the supplied case weights.

```sh
./vow replay examples/replay/invoices.vow examples/replay/invoices.json examples/replay/invoices.jsonl
./vow replay examples/replay/loans.vow examples/replay/loans.json examples/replay/loans.jsonl
```

| Example | Matched | Disagreed | First disagreement |
| --- | ---: | ---: | --- |
| [Invoice clearance](../../../../../examples/replay/invoices.vow) | 168,163 | 17 | 14 cases cleared before the goods receipt and 3 before the invoice entry. |
| [Loan offers](../../../../../examples/replay/loans.vow) | 2,932 | 843 | The customer accepted the older of two open offers. |

The loan log has no request lists. Replay can compare which offer the process accepts. It cannot tell whether the process issued the same ledger request as the original system. These counts describe the sample logs only.

## What do tied timestamps hide?

The [review rule](../../../../../examples/replay/invitations.vow) allows one invitation per paper. In the [PM4Py reviewing sample](https://github.com/process-intelligence-solutions/pm4py/blob/4129361f7b1a4ddd60128a55e999cff0566e463e/tests/input_data/reviewing.csv), all 100 cases record `invite reviewers` twice. In 98 cases at least two events share a timestamp. The [weighted example](../../../../../examples/replay/invitations.jsonl) uses two short synthetic sequences to reproduce those counts. The tie comes *after* the second invitation in the example.

Run each comparison separately. Both return status 1.

```sh
./vow replay examples/replay/invitations.vow examples/replay/invitations.json examples/replay/invitations.jsonl
sed 's/"ordered"/"exclude"/' examples/replay/invitations.json > /tmp/exclude.json
./vow replay --strict examples/replay/invitations.vow /tmp/exclude.json examples/replay/invitations.jsonl
```

| How to handle ties | Matched | Disagreed | Excluded |
| --- | ---: | ---: | ---: |
| Keep the supplied order | 0 | 100 | 0 |
| Skip the whole case | 0 | 2 | 98 |

The filter discarded 98 disagreements. Every remaining case still disagrees. Use `ordered` only when the source gives you a reliable order. A timestamp alone cannot tell you whether two invitations are retries.
