# Does the bonus apply to each credit or to their sum?

A club used to give ten points on validation and ten on claim. A new edition gives nine and thirteen. Which member promise did the owner approve?

| Candidate | [One or two extra points on each credit](entitlements/promise.fox) | [At least two extra points per pair](entitlements/paired.fox) |
| --- | --- | --- |
| [Eleven and twelve](entitlements/approved.fox) | Eligible | Eligible |
| [Nine and thirteen](entitlements/rebalanced.fox) | Retained on the first credit | Eligible because $9 + 13 = 20 + 2$ |
| [Eleven and ten for tier three](entitlements/loss.fox) | Retained on the second credit | Retained because $11 + 10 < 20 + 2$ |

Source builds after v0.4.0 support the following contract.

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

## What the proof covers

For each contracted port, [`totals`](../../Fox/Migration/Entitlement/Amounts.lean) relates the executable update to the mathematical predicate `Totals`. The checker carries at most one pending entry per port, as shown by `bounded`. The graph state contains the ordinary frame and pending amounts. Two paths reaching the same frame can require separate checks when they differ on the first credit.

[`soundFrom`](../../Fox/Migration/Entitlement.lean) extracts each edition's amounts independently and compares disjoint pairs over every finite continuation. It preserves answer boundaries, ordering, multiplicity, other fields, states, refusal reasons and deadlines. [`Review.entitlements`](../../Fox/Migration/Review.lean) applies that result at every reviewed root. The [Lean test](../../tests/ProofTests/Entitlements.lean) compares 625 four-credit sequences to two integer inequalities. The [CLI tests](../../runtime/tests/entitlements.py) replay both editions, including a self-loop where two low credits expose a violation.

The search covers ordinary cases over a finite event alphabet. Its existing state and transition limits include the additional memory. A successful review is read-only. Publishing the complete population remains the host's responsibility.
