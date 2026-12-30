# Can every old case move together?

Run `bash scientific-guide/uncertainty/editions/check.sh` from the repository root after `lake build vowfox`. The two examples test different reasons to withhold an entire change. Neither moves a live case.

## Immediate access to a shared resource

A laboratory promises every existing pass holder immediate entry on request and the corresponding admission work. Anyone inside can leave and receive the closing work. A lab with three possible customers and three seats proposes moving to two seats. In [the original flow](Original.fox), seats count only when a person is inside. [The visit process](pass.fox) issues, admits and closes each pass exactly once along a successful visit.

The [script](check.sh) constructs a two-seat variant and another that reserves a seat at issue time. For the latter, the local possibility check asks for two simultaneous unspent passes because three are impossible. All three models pass their own strict checks. The independent promise to the old holders stays fixed across all three comparisons.

[Explore.lean](Explore.lean) enumerates the reachable three-case populations with the actual flow dispatcher, including blocked attempts. It checks that the visible tags distinguish the full reachable populations in each model. [audit.py](audit.py) then keeps the original holder identities and searches every continuation of each target population. It checks both the successor and the work of each protected action. It follows new sales too. A blocked attempt has no effect, so it need not be enqueued again. No progress assumption is needed for this immediate safety property.

| Target | Reachable populations | Attempts checked | Eligible whole starting populations out of 64 | Absent | Fail immediately | Fail later |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Three seats | 64 | 576 | 64 | 0 | 0 | 0 |
| Two seats counted on entry | 63 | 567 | 44 | 1 | 3 | 16 |
| Two seats reserved on issue | 56 | 504 | 56 | 8 | 0 | 0 |

For one old pass and two customers who have yet to apply, the first failure under the smaller rule takes five attempts. Issue a pass to the second person and let them enter. Repeat for the third. The first person's admission is now blocked. Checking only the old holders' actions, every pair of customers or every sequence of four attempts misses this example.

### An independent criterion

Write `A` for people already inside, `I` for outstanding old passes, `F` for people who can still obtain one and `C` for capacity. Each customer can visit once. No one can be forced to leave. All four stages, including spent, must retain their identities.

* Counting on entry requires `A ≤ C` and either `I = 0` or `A + I + F ≤ C`. With no outstanding passes the only old duty is to permit departures. Otherwise, when the sum exceeds capacity and the initial occupancy fits, choose one old holder to wait. There are at least `C − A` other people who can fill the vacancies. Admit them first, issuing passes as needed. Conversely, if the sum fits, issuing and entering cannot increase it and departing decreases it. Each outstanding holder can enter.
* Reserving at issue requires exactly `A + I ≤ C`. Entry preserves this sum and departure decreases it. Issuing a pass that would take it over the limit is blocked. Every admissible view in the example can be reached by completing spent visits first and then issuing the active passes.

The program checks both criteria on all 64 possible old populations. Each number counts separate proposed releases of the **entire** population. Neither two-seat rule works from every old population. No result authorises selecting a subset of customers to migrate.

## Keeping a promised deadline in one edition

[windows.py](windows.py) compares the [original](../../../docs/examples/upgrade/before.fox), the [declared rename](../../../docs/examples/upgrade/after.fox), a blanket six-minute edit and [a single target edition with two entitlements](windows.fox). It checks state, age, wake, ordered answers, work and refusal reasons against an independent implementation. It translates only the approved state name for comparison.

The old panel has three stages, nine ages and five inputs, including a stale job ID and a wake. The rename and the combined edition agree on all 135 old replies. Retiming changes 49. The combined edition also handles 117 new requests, for 657 comparisons across the four sources. At 300,001 ms the old entitlement cancels the job and rejects the late completion. The blanket edit accepts the completion and sends no cancellation.

The old and new entitlements are facts in one target edition. No request chooses a source version. The host must know which entitlement a case has. Where the fact has been lost, obtain authorised evidence or retain the entire current population. The static `migrate` command accepts the rename and returns inconclusive for both wider edits. Agreement on this finite panel cannot replace a continuation proof or authorise a cutover.
