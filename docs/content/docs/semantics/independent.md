---
title: Combining cases
sidebar:
  label: Combine cases
  order: 6
---

One [review case](../../../../examples/reviews.vow) contains three support tickets, A, B and C. Can A in case 1 time out while B in case 2 still waits for AI? Each case can start its own tickets. There is no limit on how many agents can work. A different model, [Shared](../../../../examples/shared.vow), lets only one ticket hold the agent at a time.

## Independent cases

Without a shared capacity, a batch reads and updates records in just one case. A case with overdue work still blocks all other cases. The [scheduler proof](../../../../Fox/Flow/Zone/Independence.lean) shows that at most one case can have overdue work in a reachable population. It also shows how to replay each case's steps in isolation.

The checker represents a group of populations as a [product](../../../../Fox/Flow/Zone/Rectangle.lean) $$X_1 \times \cdots \times X_k$$. Each $$X_i$$ selects records and clock zones from the same one-case table. Unions of products keep track of alternatives. For example, “exactly one case is waiting” for two cases takes two products, one for each possible waiting case.

Let $$R$$ contain the states with no pending expiry. Write $$\operatorname{Reach}_1(X)$$ when one case can reach some state in $$X$$ from its start. The [reachability theorem](../../../../Fox/Flow/Zone/Reach.lean) gives an exact test for $$k > 0$$.

$$
\begin{gathered}
\operatorname{Reach}_k(X_1 \times \cdots \times X_k) \iff \\
\exists \ell \in \{1,\ldots,k\},\quad
\operatorname{Reach}_1(X_\ell) \\
{}\land \bigwedge_{j \ne \ell}\operatorname{Reach}_1(X_j \cap R).
\end{gathered}
$$

Run each case except $$\ell$$ to its target with no expiry pending. Its clocks stay put while the other cases run. Run $$\ell$$ last, so it may end with work overdue. Conversely, every reachable population has this form because two cases cannot both have overdue work.

## Search the combinations

The [search](../../../../Fox/Flow/Zone/Search.lean) applies this test to each product for an outer `EF` and looks for a reachable counterexample for an outer `AG`. To establish local reachability, it first tries an incoming event and, if needed, the earliest expiry. Lean checks these steps against the host rules. If the short search misses, the checker computes the backward fixed point.

For `possible(deadlock)`, the checker tries a short sequence of requests and expiries, moving to the next slot when the current one has no successful trial. In [Reviews](../../../../examples/reviews.vow), all three requests can time out. The flow accepts no human answers, so the reviews stay in the queue. Lean checks that at least one case is unfinished and that no slot has a successful next batch. If the sequence misses a deadlock, the usual zone search still runs.

For [nested assertions](../../../../Fox/Flow/Zone/Composition.lean), each backward step selects one case to act and requires every other case to have no pending expiry. A shared capacity requires a joint table because one case's records can prevent another case from starting.

## Shared capacity and symmetry

In [Shared](../../../../examples/shared.vow), the capacity limit counts how many requests use the agent. Swapping two cases preserves that count. An assertion about case 2 can still change if the swap moves case 2. For each joint table, the checker fixes the indices mentioned in the queries that use it, including inside nested path formulas.

Let $$I$$ be those indices. A [permutation](../../../../Fox/Flow/Zone/Permutation.lean) $$\pi$$ maps each position in a representative row back to its original position. For records $$p$$ and clock valuations $$v$$, the reordered population satisfies

$$
\pi(i)=i \quad (i \in I),\qquad
p'_j=p_{\pi(j)},\qquad v'_j=v_{\pi(j)}.
$$

The checker sorts the remaining cases by their records, including undo stacks and journal credits. It stores the permutation on the transition. When working backward, it maps the destination's clock constraints to the original positions before applying resets. Two cases with identical records may have different ages. The checker computes their decision once and keeps separate transitions and clock constraints.

The scheduler processes the first case with overdue work. This rule would make the case order observable if two cases could be overdue at once. Only one case advances at a time, and an overdue case blocks the others. The [step proof](../../../../Fox/Flow/Zone/Symmetry.lean) uses that invariant to match successful batches, refusals and failures in both orders. The [temporal proof](../../../../Fox/Flow/Zone/Orbit.lean) covers every assertion whose case indices belong to $$I$$. Lean checks each permutation and reconstructs the transitions for every position when validating the table.

An outer `EF` asks whether the initial population can reach the target. The [backward search](../../../../Fox/Flow/Zone/Search.lean) stops as soon as its growing set contains that initial population. For `AG`, the same test searches for a counterexample. To rule out a path, the set must stop growing. Nested formulas still need their complete sets because a surrounding formula may inspect other populations.

[How many cases must the compiler keep?](cutoffs.md)
