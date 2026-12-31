# A quote that changes only after the next request

A job can finish for its quoted amount or its most recent revision. In both editions a new job starts with its quote, revision and spending limit equal. Using the limit copies it into the revision. Every new job therefore finishes for the same amount in either edition.

Try the development executable from the repository root.

```sh
v=.lake/build/bin/vowfox
d=scientific-guide/uncertainty/quotes
"$v" diff --exact "$d/quote.fox" "$d/revision.fox"
"$v" migrate --review "$d/population.json" "$d/quote.fox" "$d/revision.fox" --json
```

The comparison succeeds for every finite continuation from fresh. The review exits 1 and withholds the entire replacement. [An earlier edition](earlier.fox) allowed an independent spending limit. The saved job has a quote and revision of 1 and a limit of 2. Finishing now publishes 1 in both editions. After `Desk.UseLimit`, `Desk.Finish` publishes 1 under [the quote rule](quote.fox) and 2 under [the revision rule](revision.fox).

## Why the range matters

The start event has 10,000 possible amounts. Even 179 amounts can exhaust the transition budget for the complete graph. The [invariant checker](../../../Fox/Equivalence/Invariant.lean) starts with up to 32 same-type field pairs across the first eight fields of each state. It removes equalities that fail at the supplied root or on a committing route, repeating after removals. This is a small instance of [Houdini candidate elimination](https://cormacflanagan.com/papers/fme01.pdf).

Discovery supplies a conjecture. The checker independently verifies the current record and every undo entry, preservation by every committing arm of both editions, and equal decisions under the strengthened domains. A single equality between quote and revision fails preservation on `UseLimit`. Proving both equal to the limit makes the argument inductive.

`Invariant.sound` gives equality of the prepared machines’ partial results on all finite lists of typed events and ages from the admitted frame. `Invariant.delay` gives equal timer lookups. The result includes refusals, ordered work and the final undo stack. Successful strict checking, a faithful export, complete roster and atomic publication each require their own evidence. If discovery fails, a bounded search can establish a concrete difference. Failure to find a difference leaves the result inconclusive.

Run `lake test -- invariant` for the 27 combinations at 1, 2 and 10,000. The [CLI tests](../../../runtime/tests/review.py) also recheck the proposed replacement offline and reject a batch containing both a safe and an unsafe job.

## Two snapshots can lose the same value

Suppose an exporter copies the quote of 1 into the ceiling in both snapshots. The changed record really is safe under the model. The real job still carries a ceiling of 2. Compare the export before converting it, using a roster and original values from a separate trusted read or a replay of the original journal.

```sh
"$v" migrate --review "$d/lossy.json" --against "$d/source.json" "$d/quote.fox" "$d/revision.fox" --json
```

The result names `job-1` and withholds the entire replacement. Remove `--against` to reproduce the false impression from the export alone. [The independent input](source.json) holds `roster` and `current`, plus `populationId` when comparing a linked flow. Each case must occur exactly once. Keep the roster order identical. The order of ordinary rows is irrelevant. Linked rows must follow the roster. Compare exact parsed values, including revisions, undo entries, ages and the complete checkpoint.

The same option goes immediately after the snapshot in `--review` and `--verify-review`. A certificate issued with the comparison requires an independent input again at verification. A successful response with `sourceCompared: true` says that the supplied values matched. Authentication, independence and completeness of the original read remain host assumptions. No comparison can recover a value absent from both inputs.
