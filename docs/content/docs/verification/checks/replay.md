---
title: Replay a log against a process
sidebar:
  label: Replay a log
  order: 4
---

A store receives two payment notifications for each order. For one order, the payment service delivered the same event twice. For the other, it sent two distinct events. Neither should result in two parcels. The delivery ID tells you which problem to investigate.

## Replay recorded work

The [shipping process](../../../../examples/replay/orders.fox) requests one shipment per order. The [event map](../../../../examples/replay/orders.json) says a payment should commit. The [log](../../../../examples/replay/orders.jsonl) contains one retry and one second payment.

```sh
./vowfox replay --out /tmp/recorded examples/replay/orders.fox examples/replay/orders.json examples/replay/orders.jsonl
./vowfox check /tmp/recorded/Orders_Shipping.replay.fox
```

The first command exits with status 1. Order O1 repeats the same delivery. Order O2 has a new delivery ID and the process refuses it. Replay groups the first disagreement in each case by stage, port and outcome, with a shortest observed prefix for each group. The output file contains only distinct matching examples. Choose a new directory for another run.

The shortest example in each group includes its log line and the event that first disagreed. In JSON, look for `logLine` and `event` under `reasons`. Both start at 1. Count retries when locating the original event, even when the displayed sequence omits them. An excluded case may have no event number.

## Reproduce a disagreement

The log records clearance before the goods receipt. Which events does a developer need to see to reproduce the disagreement? Try the [invoice log](../../../../examples/replay/invoices.jsonl).

```sh
./vowfox replay --strict --repro /tmp/invoice-repro --redact \
  examples/replay/invoices.fox examples/replay/invoices.json examples/replay/invoices.jsonl
```

Replay exits with status 1. Fourteen cases have only the invoice when someone tries to clear it. Three have only the goods receipt. The new directory contains one example of each disagreement, with the original weights. Both stop at the attempt to clear the invoice.

The [reproduction script and counts](../../../../../scientific-guide/uncertainty/replay/README.md) trace these four sequences to the [BPI Challenge 2019 purchasing log](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/). Of 251,734 items, 168,180 met the selection criteria and had a strict order. The proposed rule agreed with 168,163. Seven further items had simultaneous receipts. Replay excludes ties, even when both possible orders would pass. The data records when events were logged. A reviewer still needs to establish which items were subject to this rule.

```sh
./vowfox replay --strict /tmp/invoice-repro/model.fox \
  /tmp/invoice-repro/mapping.json /tmp/invoice-repro/failures.jsonl
```

You can copy the directory to another machine with the same version of `vowfox`. Run the command in `manifest.json` from that directory. The bundle includes the model, imported sources and event map. `--repro` requires a new directory and writes nothing when there are no disagreements. Use `--out` separately to export matching process examples.

Replay starts with the shortest recorded prefix in each group and tries removing earlier events. Each removal must reproduce the disagreement at the same original event. The manifest lists the original line, event and retained event positions, all starting at 1. For a flow, replay adjusts each case's delays to preserve the times of the retained events.

Each example has a budget of 128 trials. When `oneMinimal` is true, removing any one more event would lose that reproduction. A different sequence of deletions might still produce a shorter example.

`--redact` replaces case keys, key fields, delivery IDs, journal IDs and receipt references in the exported log. Equal identifiers stay equal within a case. Replay checks the renamed example before writing it. Review the files before sharing them. Amounts, times, role names, source files, the event map and terminal output can still contain sensitive information.

## Can overlapping calls explain these replies?

In the [deadline process](../../../../examples/deadline.fox) the first answer is due at age 300,000 ms. The [recorded race](../../../../examples/replay/race.json) starts one millisecond earlier. Both the reply and a retry could have arrived at any tick from 0 to 2. Run this with a development build after v0.5.0.

```sh
./vowfox replay --history examples/deadline.fox examples/replay/race.json --json
```

The result is `ambiguous`. If the answer arrives at tick 0 and wins the tie, the ticket closes. If it arrives at tick 2, expiry has already cancelled the draft and assigned a person. The input itself is then refused. Inspect `matching` and `contrary` for the call order, actual times, requests, complete replies and names of the facts that failed. Each request can be sent separately to `run` with a bundle of the same process. Treat these traces as private case data.

### Supply the clock evidence

Use one JSON object. The initial record has `state`, `fields`, `stack` and `ageMs`. Set time zero at that snapshot. Include **every completed call** on that one ordinary case, including wakes and undos. Each entry in `calls` has a unique nonempty `id`, a typed `event` and the earliest and latest possible effect times `fromMs` and `toMs`. Both endpoints are included. Times are nonnegative integer milliseconds on the same timeline. The order of the array gives no precedence.

Give each call one form of evidence.

* `observed` is the entire ordinary reply without explanations. It constrains the age, wake, saved record, stack, individual answers and ordered requests. A single observed age can rule out earlier placements.
* `confirmed` gives only known facts. Choose among `decision`, `state`, `reason` and either `requestPorts` (complete ordered list) or `hasRequest` (one occurrence). A match establishes only those facts. The decision alone can miss work caused by an expiry.

By default, two calls at the same tick may happen in either order. If the first operation completed before the second began, preserve that evidence even when both were rounded to the same tick. For instance, add this property to the race object to require the reply to go first and the retry to follow exactly one millisecond later.

```json
{"links": [{"before": "reply", "after": "retry", "minMs": 1, "maxMs": 1}]}
```

The example then becomes `consistent`. A link without gap bounds fixes the order and permits a tie. Use exact differences if a common clock offset cancels. Otherwise the checker permits every choice inside the supplied windows that satisfies all links. Bounds on individual clocks alone can admit physically impossible schedules.

### Interpret the result

| Status | Exit | What the supplied history establishes |
| --- | ---: | --- |
| `consistent` | 0 | All admitted schedules reproduce the claims. |
| `ambiguous` | 1 | At least one schedule matches and another disagrees. |
| `inconsistent` | 1 | No schedule matches all claims. A contrary trace illustrates one failure. |
| `invalid` | 2 | Correct the history, for example a missing call reference, cycle or impossible time bounds. |
| `inconclusive` | 3 | No complete classification. Keep any replayed witness. |

For a complete result `possible` says whether at least one schedule matches and `universal` says whether all do. A search can settle ambiguity as soon as both witnesses exist. It can cover long windows without testing each millisecond. The checker accepts up to 256 completed calls per case and visits at most 4,096 search regions per case. `regions` counts the branches visited. `reused` counts previously checked continuations. `stable` counts calls proved to preserve a common position throughout their windows. `simultaneous` counts calls at a single fixed tick when every possible next call has the same effect on the evidence, saved frame and age at each step. These checks can settle a case without branching. Even a short history with different effects can exhaust the budget.

A completed [classification](../../../../../Fox/CLI/History.lean) describes the set of outcomes over the decoded rows. A matching outcome means every claim holds on one schedule. A contrary outcome means at least one claim fails on one schedule. Lean checks the relation to [elapsed replay](../../../../../Fox/Application/Elapsed.lean) and requires a [witness](../../../../../Fox/Application/Verdict.lean) for each reported outcome. Parsing JSON and establishing that the log records what actually happened remain outside this proof.

### Compare independent cases

For several independent records of the same process, wrap the histories in a `cases` array. Give each a distinct `caseId`. Each snapshot sets its own time zero. Call IDs and links are local to that case.

```json
{"cases": [
  {"caseId":"T1", "initial":{"state":"fresh","fields":{},"stack":[],"ageMs":0},
   "calls":[{"id":"a","fromMs":0,"toMs":1,"event":"Desk.Ask","confirmed":{"state":"Waiting"}}]},
  {"caseId":"T2", "initial":{"state":"fresh","fields":{},"stack":[],"ageMs":0},
   "calls":[{"id":"a","fromMs":0,"toMs":1,"event":"wake","confirmed":{"decision":"idle"}}]}
]}
```

Read the witnesses under each entry in `cases`. A joint match needs a matching schedule for every record. A single contrary schedule can defeat universality. If any case is unresolved the batch withholds both flags. The batch limit is 1,024 calls in total. Keep a single record intact even if it exceeds the limit.

Missing operations, an unfinished call that may have taken effect, a shared resource across cases or a clock outside its bounds can invalidate the interpretation. This mode checks the supplied evidence against the process. It cannot certify a deployment's locking, delivery or log completeness. Use mapped log replay for journals and linked flows. Never treat cases competing for one resource as independent.

## Which branches did the log exercise?

Run the four [handoff cases](../../../../examples/replay/handoff.jsonl) with branch coverage.

```sh
./vowfox replay --coverage --exact examples/handoff.fox \
  examples/replay/handoff.json examples/replay/handoff.jsonl
```

```text
4 matched, 0 disagreed, 0 excluded, 1 duplicate delivery
matching cases exercised 4/4 explicit branches and 1 default route
```

The four branches open a ticket, accept an answer, escalate uncertainty and handle expiry. A late answer takes the expiry branch and then the default refusal in `Queued`. Each branch counts once across matching cases. A shared handler counts once per state and event. A retry, an idle wake, undo and journal corrections add no branches of their own. Excluded and disagreeing cases contribute nothing, even when their first few events match.

Use `--json` for `branchCoverage.hits`, `missed` and `defaults`. The first two lists cover the explicit handlers. The last lists default routes that ran. A missed branch may be unreachable under the mapping. Coverage leaves the replay exit code unchanged. For a [linked flow](#replay-a-linked-flow), inspect each participant separately. [Contract coverage](results.md) asks whether the requirements specify the decisions for every valid input.

## Describe a case

Supply one JSON object per line. Give each case a unique `key` and an `events` array in time order. Each event needs a `name`, a nonnegative `atMs` and the port's named `fields` if any. Use strings for keys and choice labels, JSON booleans for flags, and integers for whole amounts and instants. Supply a decimal with the declared number of fractional digits. A pricing input can use `{"price":100.00,"tier":"Regular"}`. Keep that precision when exporting JSON. An optional positive `weight` counts equivalent cases. The [loan](../../../../examples/replay/loans.jsonl) and [invoice](../../../../examples/replay/invoices.jsonl) fixtures use aggregate counts, synthetic keys and relative times.

## Check the work requested

To check what the process asked another system to do, add `requests` to an event. Here the process must request shipment of the order that was paid.

```json
{"name":"paid","delivery":"a","atMs":0,"fields":{"order":"O1"},"requests":[{"port":"Warehouse.Ship","fields":{"order":"O1"}}]}
```

Vowfox compares the entire list in order, including repeated requests and every typed field. Use `"requests":[]` when you observed no work, including on a duplicate delivery. Omit the field when the log only records the outcome. Replay warns about missing lists on matching cases when the process declares a sink. If a timeout runs before an incoming event, list its requests first, followed by the event's requests. A late reply can be refused even though the timeout assigned the case to a person.

The shipping contract requires one request on payment. A limit of `at most 1` alone would also allow zero. Neither the contract nor a matching request log establishes that the warehouse shipped the order. For that, record a separate receipt.

## Compare each recorded outcome

In the map, give each label a port. Use `wake` for a timer observation. The default `expect` is `commit`, which accepts any committed state. You can require a particular destination state, `reject Reason`, or `idle` for a wake.

`vowfox replay` can read a different outcome for each occurrence of an event. A bank may report the wrong amount first and correct it later. Map the label with `{"label":"refunded","port":"Bank.Refunded","expect":"recorded"}` and keep the same name on both events.

```json
[
  {"name":"refunded","atMs":300005,"fields":{"order":"B","amount":10.00},"outcome":"reject WrongAmount","requests":[]},
  {"name":"refunded","atMs":300006,"fields":{"order":"B","amount":19.99},"outcome":"Refunded","requests":[]}
]
```

With `recorded`, each event needs a concrete `outcome`. Supply the destination state, a refusal the port can return, or `idle` on a wake. The event after an overdue timer records its own outcome and both sets of requests. A fixed mapping refuses an `outcome` field. On a duplicate delivery, repeat the original outcome with an empty request list.

## Require complete observations

A log saying only that a refund succeeded would accept both automatic payment and a manager's review. Use `--exact` with cases approved independently of the rules under test.

```sh
./vowfox replay --exact examples/limit.fox examples/replay/limit.json examples/replay/limit.jsonl
./vowfox replay --exact examples/handoff.fox examples/replay/handoff.json examples/replay/handoff.jsonl
```

The [three refund cases](../../../../examples/replay/limit.jsonl) cover one cent below the limit, the limit itself and one cent above. The [handoff log](../../../../examples/replay/handoff.jsonl) covers silence, a timely answer, a late answer and a repeated delivery. Each mapped label needs a specific outcome or `"expect":"recorded"` with an outcome on the row. Every row must include the complete ordered `requests` list, including `[]` for no work. Exclusions fail the check. With `--exact --out`, any disagreement prevents export.

## Replay a linked flow

Two orders share one [packing bench](../../../../examples/dispatch/flow.fox). The second order is blocked until the warehouse packs the first parcel. The [recorded attempts](../../../../examples/replay/dispatch.jsonl) include a wrong parcel, the retry and both collection requests.

```sh
./vowfox replay --exact examples/dispatch/flow.fox examples/replay/dispatch.json examples/replay/dispatch.jsonl
./vowfox replay --exact examples/advanced/checkout.fox examples/replay/checkout.json examples/replay/checkout.jsonl
```

A [flow map](../../../../examples/replay/dispatch.json) uses the participant alias in each port. Each line starts an independent population with a unique `key`, a positive `cases` count and an ordered `events` array. The second attempt in the packing example looks like this.

```json
{"case":2,"afterMs":0,"name":"buy","fields":{"parcel":"B"},"outcome":"blocked","states":{"Sale":"fresh","Pack":"fresh"},"requests":[]}
```

Number cases from 1. Measure `afterMs` from the last committed batch for that case. A blocked attempt leaves the case unchanged. Use `commit` or `blocked` for the outcome. Exact replay compares all participant stage names for that case and every external request in order. Internal links run within the batch. The [checkout log](../../../../examples/replay/checkout.jsonl) shows a payment at 30 minutes and a separate late payment. When a timer is due, record the `Cart.wake` batch before the late payment. Flow replay counts populations and does not export histories with `--out`.

For a flow inside a flow, write the whole name. The [release map](../../../../examples/replay/release.json) points `text edited` at `Text.Editorial.Reviewer.Sign`, and the [release log](../../../../examples/replay/release.jsonl) records the stage under `Text.Editorial`.

### Which attempts used the bench?

```sh
./vowfox replay --coverage --exact examples/dispatch/flow.fox \
  examples/replay/dispatch.json examples/replay/dispatch.jsonl
```

Four batches commit. When the second order tries to take the occupied bench, both participants propose work and the host rolls it back. A later attempt to pack the wrong parcel reaches a refusal in `Pack`. The two attempts both say `blocked` in the log. Only the refusal exercised a decision that stood.

With `--json`, `branchCoverage.blocked` counts attempts by cause. Look under `participants.Pack` for `commits`, `refusals`, `rolledBack` and `missed`. The packing example reaches all four explicit branches across both participants, including the internal request to prepare a parcel. A branch seen only in a rollback stays in `missed`. A call to a finished participant runs no handler. Each alias has its own counts, even when two aliases use the same process. Only whole matching populations contribute.

## Replay an undo

The budget and printing logs below include specific outcomes and complete request lists. You can also use `--exact` with these files.

An owner reserves 20 units, then another 5. A third reservation exceeds the budget. The owner undoes the last successful reservation, and the same undo arrives a second time. Publication must apply exactly 20 units.

```sh
./vowfox replay --strict --out /tmp/drafts examples/budget.fox \
  examples/replay/budget.json examples/replay/budget.jsonl
```

[Map the button](../../../../examples/replay/budget.json) to `undo` with no fields. Give the [two deliveries](../../../../examples/replay/budget.jsonl) the same `delivery` ID. A refusal leaves the undo stack alone. Publication clears it, so a later undo returns `reject NothingToUndo`. The exported example contains one successful undo.

## Check a corrected receipt

A print shop starts a run of 12 copies. The press reports 8 left, then corrects the credit on receipt `a` from 4 copies to 2. That leaves 10 to print. The [event map](../../../../examples/replay/printing.json) reads the recorded outcome for each correction.

```json
{"atMs":4,"name":"fix","id":"b","revision":2,"fields":{"actor":"Press","receipt":"a","amount":2},"outcome":"Printing","delivery":"d","requests":[]}
```

```sh
./vowfox replay --strict --out /tmp/jobs examples/printing.fox \
  examples/replay/printing.json examples/replay/printing.jsonl
./vowfox check --strict /tmp/jobs/Print_Orders.replay.fox
```

Give every event in a [journal](../../language/receipts.md#correct-one-entry-in-a-journal) its command `id` and expected `revision`, including ordinary inputs. Start at revision zero. A successful post advances it by one. Use the same key syntax for IDs and receipt references as for other Fox keys.

| Mapped port | Required fields | Effect |
| --- | --- | --- |
| `amend` | `actor`, `amount` | Set a new total. |
| `correct` | `actor`, `receipt`, `amount` | Replace the credit on a receipt. |
| `reverse` | `actor`, `receipt` | Remove the credit on a receipt. |

Use the source name for `actor` and a whole number for `amount`. In the [log](../../../../examples/replay/printing.jsonl), the retry of delivery `d` at 5 ms never reaches the journal. At 6 ms the same command arrives as a new submission, so the journal returns `reject Duplicate`. Changing an accepted command while keeping its ID gives `reject ConflictingId`. The exported `history` records submissions, including refusals. Replay checks the supplied actor against the rule. The host authenticates the actor.

## Choose which events to include

Choose `ties` as `ordered` to trust the supplied order or `exclude` to skip tied cases. Choose `missing` as `error` or `exclude` for incomplete, unmapped or out-of-order observations. Exclusions have separate counts and reasons. With `replay --strict`, any exclusion fails a comparison before matching cases are exported. If no case can be compared the result is inconclusive.

The host owns one durable record per case key. Set `caseField` to a fixed key such as `order` to check the routing of events carrying that field. Keep the same `delivery` ID within a case on a transport retry. Reusing an ID with changed content is a disagreement. A new business attempt gets a new identity and passes through the process rules. Use an [exchange](../../../../examples/retry.fox) to refuse stale replies.

[Replay eight cancellations and shipments](recorded-cases.md) or [see why excluding tied timestamps matters](recorded-cases.md#what-do-tied-timestamps-hide).
