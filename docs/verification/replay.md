# Replay a log against a process

A store receives two payment notifications for each order. For one order, the payment service delivered the same event twice. For the other, it sent two distinct events. Neither should result in two parcels. The delivery ID tells you which problem to investigate.

## Replay recorded work

The [shipping process](../../examples/replay/orders.vow) requests one shipment per order. The [event map](../../examples/replay/orders.json) says a payment should commit. The [log](../../examples/replay/orders.jsonl) contains one retry and one second payment.

```sh
./vow replay --out /tmp/recorded examples/replay/orders.vow examples/replay/orders.json examples/replay/orders.jsonl
./vow check /tmp/recorded/Orders_Shipping.replay.vow
```

The first command exits with status 1. Order O1 repeats the same delivery. Order O2 has a new delivery ID and the process refuses it. Replay groups the first disagreement in each case by stage, port and outcome, with a shortest observed prefix for each group. The output file contains only distinct matching examples. Choose a new directory for another run.

## Describe a case

Supply one JSON object per line. Give each case a unique `key` and an `events` array in time order. Each event needs a `name`, a nonnegative `atMs` and the port's named `fields` if any. Use strings for keys and choice labels, JSON booleans for flags, and integers for whole amounts and instants. Supply a decimal with the declared number of fractional digits. A pricing input can use `{"price":100.00,"tier":"Regular"}`. Keep that precision when exporting JSON. An optional positive `weight` counts equivalent cases. The [loan](../../examples/replay/loans.jsonl) and [invoice](../../examples/replay/invoices.jsonl) fixtures use aggregate counts, synthetic keys and relative times.

## Check the work requested

To check what the process asked another system to do, add `requests` to an event. Here the process must request shipment of the order that was paid.

```json
{"name":"paid","delivery":"a","atMs":0,"fields":{"order":"O1"},"requests":[{"port":"Warehouse.Ship","fields":{"order":"O1"}}]}
```

Vowfox compares the entire list in order, including repeated requests and every typed field. Use `"requests":[]` when you observed no work, including on a duplicate delivery. Omit the field when the log only records the outcome. Replay warns about missing lists on matching cases when the process declares a sink. If a timeout runs before an incoming event, list its requests first, followed by the event's requests. A late reply can be refused even though the timeout assigned the case to a person.

The shipping contract requires one request on payment. A limit of `at most 1` alone would also allow zero. Neither the contract nor a matching request log establishes that the warehouse shipped the order. For that, record a separate receipt.

## Compare each recorded outcome

In the map, give each label a port. Use `wake` for a timer observation. The default `expect` is `commit`, which accepts any committed state. You can require a particular destination state, `reject Reason`, or `idle` for a wake.

`vow replay` can read a different outcome for each occurrence of an event. A bank may report the wrong amount first and correct it later. Map the label with `{"label":"refunded","port":"Bank.Refunded","expect":"recorded"}` and keep the same name on both events.

```json
[
  {"name":"refunded","atMs":300005,"fields":{"order":"B","amount":10.00},"outcome":"reject WrongAmount","requests":[]},
  {"name":"refunded","atMs":300006,"fields":{"order":"B","amount":19.99},"outcome":"Refunded","requests":[]}
]
```

With `recorded`, each event needs a concrete `outcome`. Supply the destination state, a refusal the port can return, or `idle` on a wake. The event after an overdue timer records its own outcome and both sets of requests. A fixed mapping refuses an `outcome` field. On a duplicate delivery, repeat the original outcome with an empty request list.

## Choose which events to include

Choose `ties` as `ordered` to trust the supplied order or `exclude` to skip tied cases. Choose `missing` as `error` or `exclude` for incomplete, unmapped or out-of-order observations. Exclusions have separate counts and reasons. With `replay --strict`, any exclusion fails a comparison before matching cases are exported. If no case can be compared the result is inconclusive.

The host owns one durable record per case key. Set `caseField` to a fixed key such as `order` to check the routing of events carrying that field. Keep the same `delivery` ID within a case on a transport retry. Reusing an ID with changed content is a disagreement. A new business attempt gets a new identity and passes through the process rules. Use an [exchange](../../examples/retry.vow) to refuse stale replies. Replay does not import journals or undo commands.

[Replay eight cancellations and shipments](recorded-cases.md) or [see why excluding tied timestamps matters](recorded-cases.md#what-do-tied-timestamps-hide).
