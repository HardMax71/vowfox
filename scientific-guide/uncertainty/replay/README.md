# When can the invoice be cleared?

Consider an illustrative requirement that a purchasing desk may clear an invoice only once it has recorded both the goods receipt and the invoice. Which histories would this rule have rejected?

Use the executable with the [public purchasing log](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/). The repository contains four weighted event sequences, a separate pair of controls and the projection script. It contains no raw purchase records or identifiers.

See [the timing sensitivity study](../observations.md#sensitivity-on-a-public-purchasing-log) for the seven tied items and the result of varying the assumed timestamp error. [Replay overlapping calls](../../../docs/content/docs/verification/checks/replay.md#can-overlapping-calls-explain-these-replies) when the observation windows and evidence are available.

## Repeat the count

From the repository root with Python 3.11 or later, download the [compressed XES](https://icpmconference.org/2019/wp-content/uploads/sites/6/2019/01/log_IEEE.xes_.gz) to a local working directory. Supply its path as `XES`. The script checks the exact file digest, streams the items and compares aggregate counts to the shipped fixture. The second command should produce an empty diff.

```sh
d=scientific-guide/uncertainty/replay
e=docs/examples/replay
python3 "$d/purchasing.py" "$XES" "$e/invoices.jsonl" > /tmp/purchasing-counts.json
diff -u "$d/purchasing.json" /tmp/purchasing-counts.json
.lake/build/bin/vowfox replay --strict --json "$e/invoices.fox" "$e/invoices.json" "$e/invoices.jsonl"
```

The [v0.5.0 release](https://github.com/HardMax71/vowfox/releases/tag/v0.5.0) includes the four sequences and rule. Use `./vowfox` and `e=examples/replay` from the standard archive to run just the last command.

| Stage | Items |
| --- | ---: |
| Input, with 1,595,923 events | 251,734 |
| Exclude items without exactly one of each selected activity | 82,839 |
| Exclude remaining items with receipt cancellations | 708 |
| Hold out equal timestamps | 7 |
| Strictly ordered items compared | 168,180 |
| Of those, both receipts precede clearance | 168,163 |
| Invoice recorded, clearance, then goods recorded | 14 |
| Goods recorded, clearance, then invoice recorded | 3 |

The last command exits 1. It counts the first disagreement on each item. A simple ordering query finds the same 17 cases. Replay adds two short examples the owner can inspect. In the [sensitivity count](purchasing.json), removing every item with another activity containing `cancel`, `delete` or `reverse` leaves 167,792 strictly ordered items and the same 17 disagreements.

All seven tied items have the two receipts recorded together before clearance. [Two synthetic controls](ties.jsonl) keep the tie and reverse file order. Replaying only those controls gives exit 3 and two exclusions. Both possible strict orders occur in the main fixture and both pass. This argument depends on the specific rule. A priority rule might distinguish the two orders.

The timestamps represent recording order. The projection preserves that order using synthetic millisecond offsets and discards actual durations. The log cannot establish whether a physical delivery was late, whether a special clearance was authorised or whether any payment was wrong. The results test a proposed policy against observed records. They provide no estimate of demand for the software.

**Data attribution.** B. F. van Dongen, [BPI Challenge 2019](https://doi.org/10.4121/uuid:d06aff4b-79f0-45e6-8ec8-e19730c248f1), 4TU.Centre for Research Data. See the [challenge description](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/) for the purchasing process and the different types of item.

## Check whether the assumed clock errors change the verdict

Run these commands from the repository root with a local development build and the same XES. Both diffs should be empty.

```sh
d=scientific-guide/uncertainty/replay
out=$(mktemp -d)
python3 -B "$d/sensitivity.py" "$XES" > "$out/sensitivity.json"
python3 -B "$d/orders.py" "$XES" .lake/build/bin/vowfox > "$out/orders.json"
diff -u "$d/sensitivity.json" "$out/sensitivity.json"
diff -u "$d/orders.json" "$out/orders.json"
```

The first calculation uses the margin between clearance and the later receipt. The second groups records by every possible order of the three calls and checks representatives with `replay --history`. For example, `GIC IGC` means either receipt can arrive first and clearance must be last. The comparison asks if all three calls could commit. No original decision replies are present in the log. This grouping depends on the absence of timers and payloads in the example. See the [sensitivity results](../observations.md#sensitivity-on-a-public-purchasing-log).
