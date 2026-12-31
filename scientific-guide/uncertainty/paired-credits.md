# Does the bonus apply to each credit or to their sum?

A club used to give ten points on validation and ten on claim. A new edition gives nine and thirteen. Which member promise did the owner approve?

| Candidate | [One or two extra points on each credit](entitlements/promise.fox) | [At least two extra points per pair](entitlements/paired.fox) |
| --- | --- | --- |
| [Eleven and twelve](entitlements/approved.fox) | Eligible | Eligible |
| [Nine and thirteen](entitlements/rebalanced.fox) | Retained on the first credit | Eligible because $9 + 13 = 20 + 2$ |
| [Eleven and ten for tier three](entitlements/loss.fox) | Retained on the second credit | Retained because $11 + 10 < 20 + 2$ |

Vowfox v0.5.0 supports the following contract.

```fox
migrate Club.Rewards process Grant at 1 -> 2 {
  contract TwoCredits {
    sink Ledger.Credit(points as prior) per 2 requests
    ensuring next.points >= prior + 2
  }
}
```

Starting at the reviewed snapshot, count future `Ledger.Credit` requests within one member's case in emission order. Requests one and two form the first pair, three and four the second, and so on. The alias `prior` denotes the old sum. The expression `next.points` denotes the proposed sum. Other ports are counted separately. A refusal leaves an open pair in place. A timer and the following arrival may complete a pair in a single turn.

**An unfinished pair has no minimum payment under this clause.** A member might never claim, in which case nine can be the only credit. The contract does not require the claim to happen. A case already awaiting collection at migration may have just one future credit. The earlier validation is outside the comparison. If a promise covers each credit separately, keep the individual clause. Never change the grouping without the owner's approval.

## Reproduce the comparison

Run from the repository root after `lake build vowfox`. In a release archive use `./vowfox` and `examples/entitlements`.

```sh
d=scientific-guide/uncertainty/entitlements
.lake/build/bin/vowfox migrate --json --review "$d/holders.json" \
  --entitlements "$d/paired.fox" "$d/before.fox" "$d/rebalanced.fox"
```

Replace `rebalanced.fox` with `loss.fox`. The result withholds all three replacements. The witness for `member-3` first records `pending: true` with the individual amounts. Its second comparison reports the two sums as `before` and `after`, with `perRequests: 2` and the first credit on each side in `firstBefore` and `firstAfter`. The last two individual payments agree even though the total misses the promised increase.

A clause must be exercised along a feasible future path for at least one member. Three members with one outstanding credit each cannot supply a pair. With no demonstrated pair the result is `inconclusive` and `unexercised` lists the clause. All cases still have to pass the safety check, including cases with no future work.

## When is a shortfall allowed?

An owner can specify `per 3 requests` or any group size of at least two. The group resets on each completion. An incomplete group at the end of a continuation has no obligation on its partial sum.

A [running floor](entitlements/running.fox) protects the member after **each** credit from this migration onwards. In `per case always next.points >= prior` the variables stand for the two cumulative amounts. The first loss in nine plus thirteen breaks the floor, even when both credits arrive in one turn. Thirteen plus nine keeps the floor but still violates a promise of an increase on each credit. A ceiling uses `<=` and has the opposite direction.

| Old and new amounts | At least two extra per pair | Running floor |
| --- | --- | --- |
| 10, 10 to 9, 13 | Pass | Fail at 9 |
| 10, 10 to 13, 9 | Pass | Pass |
| 50, 50 to 92, 10 | Pass | Pass at 92 and 102 |
| 50, 50 to 89, 10 | Fail | Fail at 99 |

The [prefix theorem](../../Fox/Migration/Entitlement/Balance.lean) uses integer sums. Suppose a claim returns the member to pending, so the pair 92, 10 can repeat. The first payment puts the member 42 points ahead. The claim spends 40 of them. Every time the member reaches the active stage we can count on at least 40 spare points. At pending we need none. The [checker](../../Fox/Migration/Entitlement/Potential.lean) tries these lower bounds for a single running floor and verifies each request against both policies. Starting an active member at the migration cut gives no credit for past payments. That member could immediately lose 40 points, which blocks the whole proposal.

The development build reports `method` equal to `running floor` and `maxCreditBound` equal to 40 for this [two-stage cycle](boundaries.md#a-proof-beyond-the-count-limit). The bound describes the proof. It never rounds a payment or limits how much a member may receive.

If this check fails, the existing search can keep up to 32 units of favourable surplus for simple floors and ceilings, then retry with exact totals. More general running predicates use exact sums. A suspected loss must replay with the actual amounts. In the 89, 10 case the member has 99 points when the old rule would have paid 100. For a single running floor, if the graph limit hides a loss the checker can [compare timed routes](boundaries.md#when-can-review-explain-a-late-loss). One example needs 1,002 calls. Another takes only 600 calls but fails at credit 1,198 during expiry. The last credit in that same turn puts the member ahead again. Use `witness.creditNumber` when present and inspect `witness.violation`. The [competing routes](entitlements/routes.py) reach the same debit with different surpluses. Only one reveals a loss within 4,096 calls. Check `witness.pathSearch` for the edge budget and use of the cycle fallback. The sensitivity test for a running predicate requires each argument to affect its truth within the first credit's declared range.

## What the proof covers

For each contracted port, [`totals`](../../Fox/Migration/Entitlement/Amounts.lean) relates the executable update to the mathematical predicate `Totals`. The checker carries at most one pending entry per port, as shown by `bounded`. The graph state contains the ordinary frame and the accounting information. With a group promise, two paths reaching the same frame can require separate checks when they differ on the first credit. A checked lower bound can cover both paths for a running floor.

[`soundFrom`](../../Fox/Migration/Entitlement.lean) extracts each edition's amounts independently and checks the selected grouping over every finite continuation. It preserves answer boundaries, ordering, multiplicity, other fields, states, refusal reasons and deadlines. [`Review.entitlements`](../../Fox/Migration/Review.lean) applies that result at every reviewed root. The [Lean test](../../tests/ProofTests/Entitlements.lean) compares 625 four-credit sequences against the corresponding pair, triple, floor and ceiling inequalities. The [CLI tests](../../runtime/tests/entitlements.py) replay both editions, including a self-loop where two low credits expose a violation.

The search covers ordinary cases over a finite event alphabet. Its existing state and transition limits include the additional memory. A successful review is read-only. Publishing the complete population remains the host's responsibility.
