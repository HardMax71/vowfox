---
title: Possible and inevitable completion
sidebar:
  label: Prove completion
  order: 8
---

A warehouse has one packing bench. In [Dispatch](../../../examples/dispatch/flow.fox) each sale holds the bench until the parcel is packed. Can both orders still finish once the first has taken the bench? Could work continue forever without the second parcel leaving?

## Can everyone finish?

For `possible(finished)`, project a successful run onto a single case. To go back, replay that case to completion in each fresh slot. The [completion proof](../../../../Fox/Flow/Zone/Completion.lean) checks that finished participants release every resource and leave no pending expiry. It also covers `always(not finished)`.

With shared resources, checking what can happen **after** a request needs more information. In [Shared](../../../examples/shared.fox), dropping the current holder of the agent could let another request start too soon. Let $$S$$ be the sum of all capacities. At most $$S$$ cases can hold resources at once. The scheduler can also have one case with overdue work.

Let $$n$$ be the total number of cases and $$r$$ the number the assertion names. A slot holds one case in the reduced search. With one bench and a million orders, `AG(EF(finished))` needs two slots. `AF(finished)` needs three.

| Check | Slots needed, up to $$n$$ |
| --- | --- |
| `possible(deadlock)` or `always(not deadlock)` | $$S+1$$ |
| `AG(EF(finished))` | $$S+1$$ |
| `AG(P implies EF(Q))` or `AG(EF(Q))` over indexed states | $$r+S+1$$ |
| `AF(P)`, `EG(P)` or `AU(P,Q)` over indexed states | $$r+S+1$$ |
| `AF(finished)` or `EG(not finished)` | $$S+2$$ |

An indexed state test can combine participant states and indexed `finished` with Boolean operators. The [selection proof](../../../../Fox/Flow/Zone/Support.lean) reserves the named cases and enough places to add every current holder and one more case. The [response proof](../../../../Fox/Flow/Zone/Response.lean) can then project a request into the smaller population and replay a possible answer in the larger one. A simpler check takes precedence when it gives a smaller bound.

For [deadlock](../../../../Fox/Flow/Zone/Deadlock.lean), keep the overdue case if there is one. Otherwise keep an unfinished case along with the holders. Starting extra fresh cases could introduce new work. To fill spare slots, first replay a reachable case that holds no resource and has no overdue timer. After replaying the holders, the extra copies have the same records and face the same resource limits as the original. None can move.

For `AG(EF(finished))`, start at an arbitrary reachable state. The [continuation proof](../../../../Fox/Flow/Zone/Continuation.lean) finds a path that finishes the holders and at least one unfinished case. It leaves all omitted cases unchanged. Repeat until everyone has finished. The global checks require finished cases to release their resources and have no timer.

## Must every path finish?

A worker can have a way to finish and still loop forever. For example, a desk might accept an update that leaves the record unchanged. Repeating that update can keep a different case waiting indefinitely. `AG(EF(finished))` can hold while `AF(finished)` fails.

The [progress proof](../../../../Fox/Flow/Zone/Progress.lean) splits a failed guarantee into two possibilities. A run can reach a sink, or it can execute infinitely many successful batches. In a finite population, at least one case acts infinitely often in the second situation. Keep that case even when none of its steps change a record. For global completion, a fresh spare slot keeps the population unfinished while the checker replays the path. At a sink it retains an unfinished case that cannot move even if other cases continue.

The [path proof](../../../../Fox/Flow/Zone/Paths.lean) also checks strong until. A violation of `AU(P,Q)` either avoids `Q` forever or breaks `P` before the first `Q`. Neither argument assumes fairness.

The [compiler](../../../../Fox/Flow/Evidence.lean) computes the bound for each assertion before constructing graphs or clock zones. It renumbers selected indices in `searchClaims`. Assertions that need the same population size share a table. Lean transfers `hostVerified` and `batchesTotal` to the original population. Checks outside these forms, such as `AX(AX(P))` or `AF(AG(P))`, keep the full population.

[Compare the two checks on Dispatch](../verification/flow-checks/limits.md#how-many-cases-matter).
