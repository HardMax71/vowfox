---
title: Migrate open cases
sidebar:
  order: 4
---

The [order desk](../../../../examples/upgrade/before.fox) sends a job to a queue. The worker has five minutes to finish before the desk cancels it. The team wants to call the waiting stage `Submitted`. A job that has already waited four minutes should still have one minute left. Sending it again would create a second job.

## Rename a live state

```sh
./vowfox migrate examples/upgrade/before.fox examples/upgrade/map.fox examples/upgrade/after.fox
```

The [map](../../../../examples/upgrade/map.fox) changes `Waiting` to `Submitted`. Omitted states keep their names. Both processes must pass their checks. After resolving imports, the declarations, fields, rules, deadlines and annotations must match under a one-to-one rename. A field can change names if its value, type and position stay the same.

## Rename a field as well

The [pricing process](../../../../examples/rates/before.fox) saves a shipping lane and a price when the cart submits an order. A new release calls the lane a service. Existing quotes must keep the original price and delivery choice.

```sh
./vowfox migrate examples/rates/before.fox examples/rates/upgrade.fox examples/rates/after.fox
```

The [pricing map](../../../../examples/rates/upgrade.fox) renames `Priced(lane, price)` to `Quoted(service = lane, price)`. An explicit payload map copies every field once in declaration order. Rename shared fields consistently across states. The checker rejects a change to the threshold, choice order, price scale or public message shape.

## Update saved records

If both editions share a layout, use [`migrate --review`](../checks/commands.md#review-a-complete-live-population) with an independent roster, the reviewed snapshot and the latest snapshot. It compares future decisions from the supplied records. For linked cases it checks one complete population. The [review theorem](../../../../../Fox/Migration/Review.lean) connects each successful typed check to the roster. A rename map alone cannot supply this evidence.

If the owner promised a change to an amount, supply the approved [migration contract](../checks/commands.md#check-a-promised-change) separately. An individual clause applies to each corresponding request, including requests issued during a timeout. A paired clause applies to disjoint pairs beginning at the migration cut. A [running floor](../checks/commands.md#a-running-floor-on-a-repeating-cycle) protects the cumulative amount after every credit. Each case begins with zero surplus at the cut. One missed obligation holds back the entire population.

When review finds a late loss by repeating a cycle, `witness.creditNumber` counts matching credits from one. The failing credit can occur before the final answer in a call. Inspect `witness.violation` and the comparisons on the last step. The [worked example](../../../../../scientific-guide/uncertainty/boundaries.md#when-can-review-explain-a-late-loss) loses a point on expiry and regains it on the claim that follows.

Plan one change for all affected cases. Include each current record and its undo stack. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. Check that the input still represents the complete active set. Publish the entire converted set together or keep the entire previous set active.

The [Lean transport](../../../../../Fox/Migration.lean) proves that an inverse rename restores the saved data under its stated conditions. The command checks compatibility and leaves storage untouched. A change to a deadline can require a business decision about earlier entitlements even when the saved field types are identical.

## Apply a map to a live roster

Vowfox v0.5.0 can apply the [job rename](../../../../examples/upgrade/map.fox) to ordinary cases. Run the following from the repository root with a local build. The equivalent MCP call is `review_migration` with the map text in `layout`.

```sh
.lake/build/bin/vowfox migrate --json --review - --map docs/examples/upgrade/map.fox \
  docs/examples/upgrade/before.fox docs/examples/upgrade/after.fox <<'JSON'
{
  "roster": ["A"],
  "reviewed": {"rows": [
    {"caseId": "A",
     "saved": {"state": "Waiting", "fields": {"job": "J"}, "ageMs": 300000, "stack": []}}
  ]},
  "current": {"rows": [
    {"caseId": "A",
     "saved": {"state": "Waiting", "fields": {"job": "J"}, "ageMs": 300000, "stack": []}}
  ]}
}
JSON
```

The proposed record is `Submitted` with the same job and age. One millisecond later the deadline expires. Resetting the age would incorrectly give the agent another five minutes. Every stored undo frame changes names under the same map. One stale snapshot, failed reload or unresolved comparison withholds the whole replacement.

For a pure state rename the [structural check](../../../../../Fox/Migration/FrameMap.lean) works even with open keys. For a field rename the [symbolic comparison](../../../../../Fox/Migration/Transport.lean) rewrites the candidate's guards and outputs in terms of the old fields. The [deadline test](../../../../../runtime/tests/live_layout.py) renames `Waiting(attempt)` to `Submitted(number)`. The public input still carries `attempt`. Work, refusal codes, stage changes and timer readings must agree. Each [proposed record](../../../../../Fox/CLI/LiveLayout.lean) must decode under the new policy with the same keys and age.

To [resume a migrated case](../../../../../Fox/CLI/LiveLayout/Public.lean), use its replacement `state`, `fields` and `stack`. Advance the saved age by the elapsed milliseconds and send the same public event. At that exact age both policies decode the event identically. The new policy takes the corresponding turn with the new private names. Each policy renders its own reply.

The pricing map above now passes live review with `method: symbolic layout`. It checks two record templates and two routes, covering all 199,998 combinations of price and tier. A different payment promise, a changed public message or a merger of states falls outside a rename.

## Change the representation of a live case

An initial filing and an appeal used to share a state. The saved round distinguishes them. This [conversion](../../../../../scientific-guide/uncertainty/permits/split.fox) makes that distinction explicit.

```fox
migrate Council.Permits process Review convert {
  state Waiting(round) when round == 1 -> Initial
  state Waiting(round) when round == 2 -> Appeal
}
```

Run from the repository root with the development build.

```sh
d=scientific-guide/uncertainty/permits
.lake/build/bin/vowfox migrate --json --review "$d/roster.json" --map "$d/split.fox" \
  "$d/before.fox" "$d/after.fox"
```

A is still on time and B is one millisecond overdue. The proposal keeps both ages. Swap the two targets and the data can still be recovered. The next wake would send the wrong escalation. The [live comparison](../../../../../Fox/CLI/LiveLayout.lean) replays the difference from a saved case and withholds the entire proposal.

The [allocation example](../../../../../scientific-guide/uncertainty/allocation/map.fox) converts `used` into `available = 4 - used` in the current record and every undo frame. When the allowance rises to 10,000 in **both** processes and the map, the same three record templates and nine routes still suffice. A reservation of one unit at 9,999 used passes under either representation. Publishing must tell planning that 9,999 units were used. Sending the one remaining unit is a behavioural change even though the data can still be recovered.

Suppose a budget has used three units and its undo stack holds one and zero. The replacement must show one unit available now, three after the first undo and four after the second. A second clause that also maps zero to four makes the conversion ambiguous. Vowfox withholds the entire replacement even though the amounts agree.

The [record check](../../../../../Fox/CLI/LiveFrames.lean) uses the declared fields, bounds and invariant of each state. Every record must have a unique result under the conversion rules. The same map must preserve future decisions and allow recovery of the original stack in order. The host still supplies the complete current roster and publishes all replacements together.

For a mapped review, [Lean connects `eligible`](../../../../../Fox/CLI/LiveLayout/Proof.lean) to the replacement in the command's JSON object. The replacement names every supplied case exactly once, in the order of `current.rows`. Match by `caseId` if the roster lists them differently. A change to the second undo entry between `reviewed` and `current` blocks the whole proposal, even when the visible states agree.

[Successive ordinary calls](../../../../../Fox/CLI/LiveLayout/Resume.lean) can start from each edition’s own returned `state`, `fields` and `stack`. Add the same elapsed time to the returned `ageMs` on each side. The proof assumes each saved record can be read back at its declared types and all work can be printed. It covers exact ages without explanations. The [permit test](../../../../../runtime/tests/resubmit.py) follows a wake, an expiry and a late refusal across both editions.

For integer units the checker recognises `units <= available`, `available >= units` and `units < available + 1` as the same limit. Changing it to `units < available` loses the right to spend the last unit. With 6,249 already used, the [review](../../../../../runtime/tests/live_layout.py) tries a reservation of exactly 3,751. Its `witness` shows the old commit and the new `OverLimit` refusal. A search that finds no difference cannot approve a replacement.

Use `convert` after the process name for a state conversion. The [approved](../../../../../scientific-guide/uncertainty/permits/before.fox) and [candidate](../../../../../scientific-guide/uncertainty/permits/after.fox) modules carry their own optional `version` labels. The command arguments determine direction, so a reverse migration must pass the same checks. Keep declarations, public messages, fixed fields, routing keys and undo capability unchanged. Use declared bounded `Int` state fields for these conversions. Omitted states keep their records. Both source policies still need their own checks.

* For a single unconditional template per state the [inverse check](../../../../../Fox/Migration/Representation.lean) tries field copies, offsets and reflections. Lean checks the composition on every source assignment, the bounds and invariant, and the step comparison. Route order must align. Repeated matches, changed undo flags and different request lists cannot silently pass. No record or public input enumeration is needed on success.
* If the records round-trip but a rule changes, [check the live stages](../../../../../Fox/Migration/LiveStages.lean). A published budget may never return to Draft. Vowfox checks every current and undo record, then verifies that neither policy can escape the proposed stages. A successful review reports `method: symbolic live stages`. Adding a deadline that reopens Draft blocks this argument.
* When the public inputs can be enumerated, Vowfox can also check all continuations from a particular record. Look for `method: layout closure` and `recovery: symbolic`. With one fixed reservation size of 5,001, a draft with 4,999 left cannot make another reservation. One with 5,001 left loses that right if the limit becomes strict.
* For a guarded change, [finite checking](../../../../../Fox/Migration/Conversion.lean) can enumerate up to 512 source records before filtering by invariants, including `fresh`. It checks every valid source record. If the private domain exceeds that limit, Vowfox tries the symbolic checks below. The [limits on enumerating public inputs and continuations](../checks/commands.md#check-agreement-from-fresh) apply separately.
* Beyond the public input limit, the checker can still try to disprove agreement. It tries single calls and pending wakes, then [solves for inputs across several calls](#find-the-earlier-inputs-that-cause-a-difference). Only a difference replayed from the saved case counts as a witness. Matching samples never authorise migration. Exit 3 leaves the entire population in place.

### Split a state by a stored value

Start with the [instalment process](../../../../../scientific-guide/uncertainty/instalments/before.fox). A record says how many units remain and whether the office is handling an initial review or an appeal. In the [next edition](../../../../../scientific-guide/uncertainty/instalments/after.fox) the state name carries the review round. The [conversion](../../../../../scientific-guide/uncertainty/instalments/split.fox) keeps the balance.

```fox
migrate Council.Instalments process Review convert {
  state Waiting(round, left) when round == 1 -> Initial(left)
  state Waiting(round, left) when round == 2 -> Appeal(left)
}
```

Run the development build from the repository root with the [two-case roster](../../../../../scientific-guide/uncertainty/instalments/roster.json).

```sh
d=scientific-guide/uncertainty/instalments
.lake/build/bin/vowfox migrate --review "$d/roster.json" --map "$d/split.fox" \
  "$d/before.fox" "$d/after.fox" --json
```

The old process admits 20,004 records. [Guarded recovery](../../../../../Fox/Migration/Guarded.lean) checks that exactly one clause applies to each valid record, including ones missing from the roster. Every selected target must have the declared fields and satisfy its bounds and invariant. The inverse reads the round from the stage and recovers the original balance. Overlapping clauses fail even if they return the same record.

Inspect `checks` before using a result.

* With `symbolic partition`, [the proof](../../../../../Fox/Migration/Partition.lean) checks that each case stays in its selected branch whenever it revisits the stage. This includes saved undo frames. The proof covers all future inputs without listing each balance. Separate cases may use different branches. The replacement still covers the entire roster.
* With `layout closure` and `recovery: guarded`, Vowfox proved recovery symbolically and checked public inputs on a finite set of frames. If `symbolicRoots` is present, it counts frames where a [continuation proof](../../../../../Fox/Migration/FrameMap.lean) covers the remaining turns. A fresh case can enter either review round. Six explicit transitions reach two such frames. This method needs an enumerable set of filing inputs.
* With `symbolic branches`, [the checker](../../../../../Fox/Migration/Branches.lean) reads each new stage back into the old representation and compares the rules there. Every new commit must go to the exact stage and fields promised by the forward conversion. [Clock checks](../../../../../Fox/Migration/Adjacent.lean) cover each commit and every adjacent pair that undo could restore.
* With `guardedTemplate: true`, the guards provably select the same expression on the valid input domain. The ordinary template checks then apply.

Try the [roster with a fresh case](../../../../../scientific-guide/uncertainty/instalments/filing.json). The [old edition](../../../../../scientific-guide/uncertainty/instalments/filing-1.fox) stores the round. The [new edition](../../../../../scientific-guide/uncertainty/instalments/filing-2.fox) chooses a stage at filing.

```sh
d=scientific-guide/uncertainty/instalments
.lake/build/bin/vowfox migrate --review "$d/filing.json" --map "$d/split.fox" \
  "$d/filing-1.fox" "$d/filing-2.fox" --json
```

Both cases qualify together under `symbolic branches`. The 20,002 possible filings need no enumeration. Changing the appeal escalation to round one gives a [two-step witness](../../../../../runtime/tests/branching.py) from case B. File an appeal and wake after 300,001 ms. If the [candidate](../../../../../scientific-guide/uncertainty/instalments/manual.fox) refuses `Accept` only at a balance of 7,777, symbolic search finds the filing amount and the subsequent refusal.

A change of round can also change the clock. In the [contest test](../../../../../runtime/tests/live_layout.py) both editions commit an appeal with three units left. At age 300,000 ms the first edition keeps the timer and wakes in 1 ms. The second enters a new stage and wakes in 300,001 ms. The witness stops the whole migration.

If the proof fails, the checker can still show a missing or overlapping branch, a collision or an invalid target on a concrete source record. It tries up to 512 records around bounds and guard literals. A search that finds no counterexample leaves the review inconclusive. A conversion cannot reconstruct facts absent from the source records.

### Find the earlier inputs that cause a difference

A consultant quotes a fee. After a cooling period the firm may apply a discount and issue an invoice. The [old edition](../../../../../scientific-guide/uncertainty/invoices/before.fox) stores the net fee. The [candidate](../../../../../scientific-guide/uncertainty/invoices/candidate.fox) stores the unused portion of a 10,000-unit allowance. Each edition passes its own checks.

```sh
d=scientific-guide/uncertainty/invoices
.lake/build/bin/vowfox migrate --review "$d/roster.json" --map "$d/map.fox" \
  "$d/before.fox" "$d/candidate.fox" --json
```

The review exits with code 1. Find `rootCaseId: London` and read `witness.steps` in order.

| Input | Observation |
| --- | --- |
| Quote 9,000 | The cooling period starts. |
| Wake after 300,001 ms | Both editions allow a discount. |
| Discount 1,223 | The old record stores 7,777 net. The new record stores 2,223 unused. |
| Invoice | Both commit. They ask accounts to collect different amounts, 7,777 and 9,000. |

The checker derives both earlier amounts from the later billing rule. Each step contains the requests and replies for both editions. [Replay tests](../../../../../runtime/tests/preimages.py) reconstruct the requests using the supplied snapshot, previous replies and elapsed times. With [one millisecond left](../../../../../scientific-guide/uncertainty/invoices/boundary.json), the first step is a wake after 1 ms. With a [reversible discount](../../../../../scientific-guide/uncertainty/invoices/undo.json), the trace begins with undo.

### When the same call repeats

Suppose filing 778 units records a balance of 7,780. Each payment removes one unit. Only the new policy refuses acceptance at 7,773. The reviewer can solve for seven payments in one search step. The [witness](../../../../../runtime/tests/acceleration.py) still contains nine separate calls, including the filing and acceptance.

A counted run repeats one input before expiry. By default successive calls can arrive at the same age. Both rules must keep their stages, and each field must change by a fixed integer amount, possibly zero. The checker tests both rules and the mapped results at **every** repetition. A refusal halfway through can invalidate a proposed count. The checker validates the expanded sequence on [both typed machines](../../../../../Fox/Migration/Distinguish.lean) and replays the concrete requests, including all undo frames. An expiry after a run takes its own step.

A change in the payment rate can require [two successive runs](../../../../../runtime/tests/scheduling.py). Start at 7,840. Pay two units at a time down to 7,800, then one at a time down to 7,773. The reviewer tries both counts together. Twenty payments followed by twenty-seven more and a refused acceptance give 48 concrete calls. This search covers two adjacent irreversible runs with different increments and a final observable difference. Each run has its own fixed input. The rate change keeps the stage clock running.

For `search.method` equal to `symbolic paths`, read the report as follows.

| Field | Meaning |
| --- | --- |
| `depthTried` | Deepest symbolic level reached, up to eight. Each counted run takes one slot. |
| `queries` | Total questions, up to 512. Add `ordinaryQueries` and `loopQueries` (zero when absent). Up to 32 of the latter can be `pairQueries` for two runs. |
| `refinements` | Extra constraints tried after an intermediate decision failed. |
| `repeatedSteps` or `repeatedRuns` | Length of one run or the two lengths in order. `expandedSteps` gives the total calls proposed for replay. |
| `noSchedule` | Proposals that cannot fit the specified gaps, expiry choices and required positive ages. Other histories may fit. |
| `clockUnknown` | Proposals for which the clock checker did not return a verdict. Both timing counts are omitted when zero. |
| `replayDeclined` | Proposals that failed verification, including a different decoded input or an incomplete timed replay. Only `witness.steps` shows a confirmed difference. |

A word can expand to 512 calls. A reversible run is capped at 64 repetitions because each reply includes the growing stack. Search considers at most 512 distinct saved roots and tries at most 512 concrete paths including direct samples. Equal snapshots can share search work. Every ID and saved value must still pass roster review.

When many cases compete, the search divides questions among prefixes and gives priority to visible differences such as a changed refusal reason. A search can miss a branch, exhaust its budget or fail to obtain a model. `solverFailed` flags an unsuccessful solver exchange. An inconclusive review exits with code 3 and supplies no replacement. A reported witness blocks the whole proposal even if only one case differs.

### When calls take time

Ten payments and an acceptance need **ten gaps**. If the first payment arrives now and each gap takes exactly 1 ms, the acceptance is possible with 10 ms left. With only 8 ms left, even the tenth payment is too late.

For an ordinary `--map` review, add `"callGapMs": {"min": 1, "max": 1}` at the top level of the [review snapshot](../../../../../scientific-guide/uncertainty/instalments/call-gap.json). The same field works in the MCP `review_migration` snapshot with `layout`. The endpoints are inclusive nonnegative integer milliseconds. Use equal numbers for a fixed gap or, for example, `{"min": 1, "max": 3}` for a range.

```sh
d=scientific-guide/uncertainty/instalments
.lake/build/bin/vowfox migrate --json --review "$d/call-gap.json" --map "$d/split.fox" \
  "$d/filing-1.fox" "$d/manual.fox"
```

Case A starts at age 299,990 ms with 7,787 units. Ten payments leave 7,777. At age 300,000 ms the old edition accepts and the new one refuses with `Manual`. The command exits with code 1 and retains both cases. Add 1 ms to A’s age in **both** snapshots. The same example now returns `inconclusive` and no replacement.

* The first `afterMs` is the wait from the cut. It can be zero or longer than the maximum gap. Every later `afterMs` must fit the supplied range, including undo and wake. Both editions receive the same delays.
* A stage change can reset `ageMs`. It never removes the gap before the next call. The [clock checker](../../../../../Fox/Migration/Timing.lean) places all calls together, then replays them from the saved age. A payment at the deadline is timely. Expiry starts one millisecond later.
* The range limits which **witnesses** the checker may report. Approval still requires the full preservation proof. A failed timing search cannot approve a migration. The host supplies the range and schedules deliveries. `--against` checks the roster and current snapshot, without attesting to the range.

### What the witness establishes

Two filings can both lead to a `Manual` refusal. One might be a first filing and the other an appeal. To tell which one triggered the refusal, read the first `beforeRequest` and `afterRequest`. Their saved states can have different names. Both policies must read the same event and age, and each must see its expected state, fields and undo stack.

For a proposed path with `callGapMs`, Vowfox checks every delivery against the original timed sequence. A replay that stops early or changes a field cannot confirm that proposal. A separate difference at the starting deadline needs no calls and shows `beforeMs` and `afterMs`.

The [Lean proof](../../../../../Fox/CLI/LiveTrace/Proof.lean) connects the request and reply objects in each step to the prepared decision function for the two programs. It assumes the programs used for review and deployment agree. The host still needs to establish which bundles were installed, whether the snapshot is current and whether the timing bounds hold.

## Check future decisions and the full release in Lean

Build the library with `lake build Fox`. Import `Fox.Migration.Declared` and `Fox.Migration.Population` for two separate arguments.

* [RouteMap.agrees](../../../../../Fox/Migration/RouteMap.lean) gives sufficient conditions for preserving decisions under an injective change of state names. Compare ordered rules, domains, reversible flags, timers and undo. A literal one-way rename may collide with a name outside the old schema. Extend it to a permutation, prove agreement on declared tags, and use [Declared.continuation](../../../../../Fox/Migration/Declared.lean) for the actual rename. This theorem checks command sequences over decoded records, with the same errors, refusal reasons and ordered requests. It assumes closure and declared current and undo tags. Validate fields and invariants separately. A field rename or a change to rule line numbers may fall outside this structural check.
* [Cohort.install](../../../../../Fox/Migration/Cohort.lean) accepts a finite roster, a reviewed population, a current population and a proposed policy. It retains the whole current value if the reviewed input has changed, the source or process identity differs, any conversion is absent, or any individual or joint check fails or is unknown. [Population](../../../../../Fox/Migration/Population.lean) specializes the operation to saved cases and connects activated values with runtime simulations under their stated premises.

The application must supply the complete set of affected cases, identify the exact approved definitions, protect the snapshot and publish atomically. Preserve the clock, processed command IDs and outbox along with the business record. A matching state name alone cannot identify the correct runtime store. The CLI does not infer a simulation proof for arbitrary upgrades.

## Validate a supplied list of cases

In v0.4.0, import [Fox.Migration.Rows](../../../../../Fox/Migration/Rows.lean) when the host supplies named rows. Start with an independently established list of affected IDs. `Rows.roster` turns a duplicate-free list into a finite key type. Supply a reviewed batch, a current batch and one conversion proposal to `Rows.install`. Each batch carries a reference to the source and a list of ID and record pairs.

Order can change. IDs must match the roster exactly once and each reviewed value must still match its current value. An extra, duplicated, stale or absent row leaves the exact current batch unchanged. `Rows.installed_iff` connects that test to the source, conversion, local and joint obligations of `Cohort.Valid`. See the [executable examples](../../../../../tests/ProofTests/Extensions.lean). The general preservation relation is a Lean interface. The CLI works on supplied snapshots and leaves installation to the host.

Building the roster from the same possibly incomplete export would hide any omission. The host supplies the independent roster, the full business record and the exact source snapshots. A matching `version` label alone cannot establish that the sources agree. The business owner specifies the joint conditions. A joint check that always passes cannot establish a capacity limit.

## When the old record lost a fact

Suppose one of three reviewers was recused. Any two possible histories leave someone eligible, but no assignment works for all three if the old record omitted the name. Recover the identity from an authorised source or define an explicit referral outcome before changing editions.

For finite, complete sets of histories and choices, [Evidence.menu](../../../../../Fox/Migration/Evidence.lean) lists choices permitted by every history with the same observation. Check only observations that can arise. `possible_iff_menus` proves that a deterministic selection exists precisely when each such menu has an entry. Granting the caller its own choice is a separate requirement. Preserve the alternatives that caller is entitled to select. [The Lean examples](../../../../../tests/ProofTests/Extensions.lean) check the missing-name case and the effect of restoring the evidence.
