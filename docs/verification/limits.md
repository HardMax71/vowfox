# Flow failures and search limits

A support desk has one agent. A ticket times out and moves to a human queue, but the flow offers no way for a person to reply. That can explain a deadlock. If the checker runs out of space while looking for a deadlock, the question is still open.

## Why did the flow check stop?

Start with the message and the [exit status](results.md#exit-status). A failed assertion or a blocked expiry gives status 1. An exhausted search gives status 3 and leaves the question open.

## How many cases matter?

In [Shared](../../examples/shared.vow), A and B compete for one agent. In [Reviews](../../examples/reviews.vow), A, B and C have independent timers. In [Dispatch](../../examples/dispatch/flow.vow), two orders compete for one bench. A slot represents one case in the search. Try the questions below in a copy of the corresponding flow, increasing the declared population to include the highest case number.

| Question or change | What the compiler checks |
| --- | --- |
| `possible(A.Queued[3] and B.Trying[2] and A.Queued[1000000])` in Shared | Three named cases need three slots. This search uses 256 control states. |
| `always(not finished[2])` in Shared | One case is named. Two slots let the checker also look for a blocked expiry. |
| `possible(finished)` in Shared | Fails. Only questions are offered, so neither participant can reach a finish. The checker uses two slots to cover expiry errors. |
| `possible(deadlock)` in Reviews | One independent case can get stuck waiting for a human. The same can happen in every case. |
| `always(not deadlock)` in Shared | Fails. Once all requests time out, no human answer is offered. Two slots suffice, including one for the holder of the agent. |
| `possible(A.Trying[1000000] and possible(B.Trying[2]))` | Both steps need a witness on a path. Two slots suffice. |
| `EX(A.Trying[1000000])` | An unnamed case could act first. The checker reserves one slot for it. |
| `always(A.Trying[2] implies possible(A.Queued[2]))` in Shared | Three slots cover the named case, an agent holder and a case with overdue work. |
| `AG(Pack.Waiting[2] implies EF(Pack.Ready[2]))` in Dispatch after removing the bench limit | Without timers or shared resources, other cases cannot block this one. One slot suffices. |

In [Dispatch](../../examples/dispatch/flow.vow), try `check 1000000 cases AG(EF(finished))` and `check 1000000 cases AF(finished)`. Both pass. The first check asks whether everyone can still finish from each reachable state. It takes two slots and eight configurations. The second asks whether every path finishes. It takes three slots and twenty configurations. A worker that can loop forever would change the [second answer](../semantics/completion.md#must-every-path-finish).

The placement of `and` matters. With `possible(P) and possible(Q)`, each part can use its own path. The checker keeps the indices from both parts. Write two separate `check` lines to give each part its own cutoff. Use `possible(P and Q)` when both conditions must hold at the same time.

In [Dispatch](../../examples/dispatch/flow.vow), replace the checks with `check 1000000 cases possible(Pack.Waiting[1000000])`. Try six benches, then 64. Both runs explore one slot and three configurations. Dispatch has no timers. In a timed flow the checker also needs room for a blocked expiry, so a large capacity can still exhaust the budget. See the [bound and its proof](../semantics/cutoffs.md#how-many-cases-does-a-check-need).

With overlapping timers, the checker can also use [clock zones](../semantics/time.md#clock-zones). When it needs the full population, [symmetry reduction](../semantics/independent.md#shared-capacity-and-symmetry) can still combine rows that differ only by a swap of unnamed cases and their timers.

## Count states, inputs and steps

After applying the [case cutoff](../semantics/cutoffs.md#how-many-cases-does-a-check-need), the graph search allows 2,000 configurations, 100,000 batch attempts per graph and 256 deliveries per batch. [Storage limits](#why-did-the-flow-check-stop) also apply to wide populations. If the checker exhausts the available searches, the result is inconclusive.

The explicit search gives each accepted endpoint a budget of 2,048 distinct payloads per configuration. For keys, what matters is which values are equal. With no saved keys or fixed offers, five key fields have 52 possible equality patterns. Eight have 4,140 and exceed the budget. An unrestricted instant also exceeds the budget. An `offer` fixes a payload and narrows the claim.

Suppose an order needs a quantity and a separate approval. The first can save any amount from 1 through 316 and finish. The second can accept one fixed offer and finish. Either can go first. There are 634 configurations, including the fresh case. Once the first participant finishes, the [successor check](../../Fox/Flow/Host.lean) rules out all 316 further inputs to it together, even while the second participant is still active. The host can still receive and refuse those inputs.

The [graph checker](../../Fox/Flow/Graph.lean) compares destinations in traversal order when possible. If several inputs reach the same destination, it checks membership in both directions.

## What if a price has 99,999 possible values?

The [refund flow](../../examples/refunds.vow) accepts amounts from 1 to 50,000 cents. The only decision is whether the amount is below 5,000. The [numeric search](../../Fox/Flow/Numeric/Search.lean) splits at 5,000 and 5,001, keeping the boundary itself separate. It finds three configurations, fresh, automatic approval and review.

[Checkout](../../examples/advanced/checkout.vow) saves a price from 0.01 to 999.99. A later payment must match the saved price and session. The checker considers equal and unequal amounts within the same interval. Two different intervals can never match. The [certificate](certificates.md#flows-and-timers) checks every value in each interval and proves that each reported successor is possible for every saved amount in that interval.

When the explicit search exceeds its payload, configuration or batch attempt budget, the numeric search can handle a single participant and one case after cutoff. It accepts open ports only. Each state and event may contain one key and one bounded number. Guards may compare a field with a constant or test fields for equality or inequality. Saved fields must be copies or constants. The search allows 128 distinct boundaries and keeps the graph limits above. Arithmetic updates, linked requests, offers, journal posts and undo still need the explicit search. An unsupported reduction leaves the result inconclusive.

## Check the memory and search budgets

A wide population can fit when few states are reachable. For example, a terminal graph with 128 cases has one row. The checker counts the slots it needs after reduction. A row of 128 cases uses 128 slots.

| Search | Budget |
| --- | --- |
| Initial population | 100,000 participant records |
| Graph | 128,000 slots across all configurations |
| Candidate populations from one row | 6,400,000 slots |
| Clock table | 100,000 candidate decisions, 100,000 new rows and 6,400,000 slots beyond the initial row |
| Clock fixed point | 64 rounds, one zone per row and 4,096 extra zones across the table |
| Independent [products of case sets](../semantics/independent.md#independent-cases) | 4,096 products. For \(k\) cases the predecessor calculation reserves \(k^2\) slots, up to 262,144. |

Identical records in one clock row share the cost of a decision. A budget message means the search stopped before it could decide the assertion.
