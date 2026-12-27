---
title: Choosing representative cases
sidebar:
  label: Choose representative cases
  order: 7
---

One agent drafts replies for many customers. While it works for A in case 1,000,000 it cannot work for B in case 2. Can we prove this by looking at just those two cases? What if a timer in a third case needs that agent?

## How many cases does a check need?

The [cutoff theorem](../../../../Fox/Flow/Zone/Cutoff.lean) applies to both independent and shared cases. A fresh case must hold no resources. Let $$n$$ be the declared population, $$r$$ the number of distinct case indices in the assertion, and $$C$$ the largest capacity (zero when there are no limits). For indexed reachability, safety and first-step checks, the search uses

$$
\begin{gathered}
k=\min(n,\max(r+d,b)), \\
b=\begin{cases}
C+1 & \text{with expiry inputs},\\
1 & \text{otherwise}.
\end{cases}
\end{gathered}
$$

The extra slot $$d$$ is one for a supported outer `AX` or `EX` and zero otherwise. The batch bound $$b$$ covers errors anywhere in the population. If a timer would exceed a limit $$c$$, keep its case and the other holders of that resource. Each holder accounts for at least one unit, so there are at most $$c$$ others before the step. The [batch proof](../../../../Fox/Flow/Zone/Blockers.lean) preserves that failure even if the assertion mentions none of those cases. An ordinary request that exceeds capacity is simply refused. Without timers, one selected case suffices to expose a batch error.

In the [million-case version of Shared](../verification/flow-checks/shared.md#what-if-many-cases-share-an-agent), naming cases 1,000,000 and 2 gives $$r=2$$. The single agent gives $$C=1$$, so $$k=2$$. A third distinct case raises $$k$$ to three. The timer test is conservative. A timer anywhere in a flow reserves space for the largest capacity, even if its expiry only releases resources.

## Which paths survive a smaller search?

The [projection](../../../../Fox/Flow/Zone/Projection.lean) deletes steps of cases outside a [selection](../../../../Fox/Flow/Zone/Selection.lean). Each retained step reads the same local records and clocks. Removing other cases can only free capacity. If the scheduler permitted the step before deletion, no other case had an overdue timer. Conversely, replay the steps at their original indices and leave the other cases fresh.

The [path proof](../../../../Fox/Flow/Zone/Simulation.lean) keeps a finite witness for `EF` or `EU`. The target still holds at the end, and every retained earlier state still satisfies the condition of `EU`. The same argument preserves a violation of `AG`. This works recursively for nested existential witnesses and nested universal safety checks over indexed states and indexed `finished`. Negation and the premise of an implication reverse the direction of the proof. At the outer level Boolean operators can combine separately supported paths, such as `EF(P) and AG(Q)`.

In an independent flow without timers, an omitted case can never block another case. The [reverse simulation](../../../../Fox/Flow/Zone/Alternation.lean) works at any intermediate state. This lets `EF`, `AG` and `EU` alternate freely over indexed predicates. For example, `AG(Pack.Waiting[2] implies EF(Pack.Ready[2]))` asks whether a waiting parcel can always be packed.

Removing a step can change the very next state. In [Dispatch](../../../../examples/dispatch/flow.vow), `AX(Pack.Waiting[1] or Pack.Waiting[2])` holds for two cases. It fails for three because case 3 can take the bench first. The [first-step proof](../../../../Fox/Flow/Zone/Next.lean) keeps a spare slot for whichever unnamed case acted. An outer `EX` can then ask for an existential witness, and an outer `AX` can check a safety property.

[Compare the bounds for completion and deadlock](completion.md) or [try a million cases](../verification/flow-checks/shared.md#try-a-million-cases).
