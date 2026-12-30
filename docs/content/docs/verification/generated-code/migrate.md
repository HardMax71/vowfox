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

If the owner promised a change to an amount, supply the approved [migration contract](../checks/commands.md#check-a-promised-change) separately. An individual clause applies to each corresponding request, including requests issued during a timeout. A paired clause applies to disjoint pairs beginning at the migration cut. One missed obligation holds back the entire population.

Plan one change for all affected cases. Include each current record and its undo stack. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. Check that the input still represents the complete active set. Publish the entire converted set together or keep the entire previous set active.

The [Lean transport](../../../../../Fox/Migration.lean) proves that an inverse rename restores the saved data under its stated conditions. The command checks compatibility and leaves storage untouched. A change to a deadline can require a business decision about earlier entitlements even when the saved field types are identical.

## Apply a map to a live roster

The source checkout after v0.4.0 can apply the [job rename](../../../../examples/upgrade/map.fox) to ordinary cases. Run the following from the repository root with a local build. The equivalent MCP call is `review_migration` with the map text in `layout`.

```sh
.lake/build/bin/vowfox migrate --json --review - --map docs/examples/upgrade/map.fox \
  docs/examples/upgrade/before.fox docs/examples/upgrade/after.fox <<'JSON'
{
  "roster": ["A"], "targetEdition": 2,
  "reviewed": {"edition": 1, "rows": [
    {"caseId": "A", "revision": 4,
     "saved": {"state": "Waiting", "fields": {"job": "J"}, "ageMs": 300000, "stack": []}}
  ]},
  "current": {"edition": 1, "rows": [
    {"caseId": "A", "revision": 4,
     "saved": {"state": "Waiting", "fields": {"job": "J"}, "ageMs": 300000, "stack": []}}
  ]}
}
JSON
```

The proposed record is `Submitted` at revision 4 with the same job and age. One millisecond later the deadline expires. Resetting the age would incorrectly give the agent another five minutes. Every stored undo frame changes names under the same map. One stale revision, failed reload or unresolved comparison withholds the whole replacement.

The [Lean comparison](../../../../../Fox/Migration/FrameMap.lean) checks a pure state rename structurally, including unbounded keys. It uses finite closure for a field rename, comparing the original turn after renaming its private records with the actual new turn. Work, refusal codes and timer readings must agree. Each [proposed record](../../../../../Fox/CLI/LiveLayout.lean) must decode under the new policy with the same keys and age.

The [deadline test](../../../../../runtime/tests/live_layout.py) renames `Waiting(attempt)` to `Submitted(number)`. The field comparison needs an enumerable input alphabet and a finite closure within the [comparison limits](../checks/commands.md#check-agreement-from-fresh). The pricing map above passes the source check, but its full price range exceeds the live enumeration limit. The result is `inconclusive`. Combining a layout change with a different payment promise, modifying a public message or merging two states falls outside this check.

## Change the representation of a live case

An initial filing and an appeal used to share a state. The saved round distinguishes them. This [conversion](../../../../../scientific-guide/uncertainty/permits/split.fox) makes that distinction explicit.

```fox
migrate Council.Permits process Review at 1 -> 2 {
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

The [allocation example](../../../../../scientific-guide/uncertainty/allocation/map.fox) converts `used` into `available = 4 - used`. The same calculation applies to every undo frame. The [inverse check](../../../../../Fox/Migration/Conversion.lean) requires exactly one result per valid source record and rules out any two distinct records with the same image. Omitted states keep their records. The target must decode every converted value and accept it under its invariants. The future check starts at the supplied cases, so both source policies still need their own checks.

Use `at` with the reviewed and target editions for a conversion. Keep declarations, public messages, fixed fields, routing keys and undo capability unchanged. The current implementation requires declared `Int` state fields and at most 512 source records before filtering by invariants, including `fresh`. The finite public input and closure limits also apply. A conversion cannot reconstruct facts absent from the source records.

## Check future decisions and the full release in Lean

Build the library with `lake build Fox`. Import `Fox.Migration.Declared` and `Fox.Migration.Population` for two separate arguments.

* [RouteMap.agrees](../../../../../Fox/Migration/RouteMap.lean) gives sufficient conditions for preserving decisions under an injective change of state names. Compare ordered rules, domains, reversible flags, timers and undo. A literal one-way rename may collide with a name outside the old schema. Extend it to a permutation, prove agreement on declared tags, and use [Declared.continuation](../../../../../Fox/Migration/Declared.lean) for the actual rename. This theorem checks command sequences over decoded records, with the same errors, refusal reasons and ordered requests. It assumes closure and declared current and undo tags. Validate fields and invariants separately. A field rename or a change to rule line numbers may fall outside this structural check.
* [Cohort.install](../../../../../Fox/Migration/Cohort.lean) accepts a finite roster, a reviewed population, a current population and a proposed edition. It retains the whole current value if the reviewed input has changed, identity or edition checks fail, any conversion is absent, or any individual or joint check fails or is unknown. [Population](../../../../../Fox/Migration/Population.lean) specializes the operation to saved cases and connects activated values with runtime simulations under their stated premises.

The application must supply the complete set of affected cases, bind the actual definitions to their editions, protect the snapshot and publish atomically. Preserve the clock, processed command IDs and outbox along with the business record. A matching state name alone cannot identify the correct runtime store. The CLI does not infer a simulation proof for arbitrary upgrades.

## Validate a supplied list of cases

In v0.4.0, import [Fox.Migration.Rows](../../../../../Fox/Migration/Rows.lean) when the host supplies named rows. Start with an independently established list of affected IDs. `Rows.roster` turns a duplicate-free list into a finite key type. Supply a reviewed batch, a current batch and one conversion proposal to `Rows.install`. Each batch carries its edition and a list of ID and record pairs.

Order can change. IDs must match the roster exactly once and each reviewed value must still match its current value. An extra, duplicated, stale or absent row leaves the exact current batch unchanged. `Rows.installed_iff` connects that test to the version, conversion, local and joint obligations of `Cohort.Valid`. See the [executable examples](../../../../../tests/ProofTests/Extensions.lean). The general preservation relation is a Lean interface. The CLI works on supplied snapshots and leaves installation to the host.

Building the roster from the same possibly incomplete export would hide any omission. The host supplies the independent roster, the full business record and trustworthy edition identities. The business owner specifies the joint conditions. A joint check that always passes cannot establish a capacity limit.

## When the old record lost a fact

Suppose one of three reviewers was recused. Any two possible histories leave someone eligible, but no assignment works for all three if the old record omitted the name. Recover the identity from an authorised source or define an explicit referral outcome before changing editions.

For finite, complete sets of histories and choices, [Evidence.menu](../../../../../Fox/Migration/Evidence.lean) lists choices permitted by every history with the same observation. Check only observations that can arise. `possible_iff_menus` proves that a deterministic selection exists precisely when each such menu has an entry. Granting the caller its own choice is a separate requirement. Preserve the alternatives that caller is entitled to select. [The Lean examples](../../../../../tests/ProofTests/Extensions.lean) check the missing-name case and the effect of restoring the evidence.
