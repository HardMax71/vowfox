# Can any population admit this proposal?

Suppose we change the offers in a [relay flow](substitution/paired/via-relay.fox). The relay tells the warehouse that parcel Y is complete just after it starts packing X. The [warehouse](substitution/paired/pack.fox) withholds collection when the labels differ. Its [replacement](substitution/pack.fox) collects X. Whether the caller can see the change depends on admission.

In the [experiment](../../runtime/tests/composition.py), completing this purchase puts both the sale desk and the relay in states that each occupy one gate slot. With only one slot, every population blocks both proposals. Even an otherwise empty population would need two slots. With two slots the caller can see the extra collection on the first purchase. Changing only the replacement's limit also exposes a difference. One side blocks while the other commits.

## Why comparing one order works

For a capacity limit $L$, let $u$ count the slots held by the current population, $v$ the old contribution of the selected order, and $w$ the contribution proposed for it. [`Host.total_set`](../../Fox/Flow/Runtime.lean) gives the new usage $u-v+w$. Since $u-v$ is nonnegative, every admitted proposal has $w \le L$. [`fitsAlone`](../../Fox/Equivalence/Locality.lean) checks this argument for each resource. This is a necessary condition. A proposal with $w \le L$ can still be blocked by another order.

[Case closure](../../Fox/Equivalence/CaseClosure.lean) therefore treats an ordinary proposal exceeding a limit by itself as a blocked call. A block keeps the saved state and emits no work. All other proposals still face the real admission check. The comparison preserves errors and excludes timed flows, open inlets and edits. The proof compares the same capacities in both editions. If they differ, the caller needs another comparison.

## What changes at twelve orders

An independent notice desk has a separate one-slot queue. A notice is fresh, sent or archived. At most one order can have a sent notice. Every combination of fresh and archived notices is reachable by sending and closing each chosen notice in turn. A final send may occupy the queue.

With the one-slot gate, the number of reachable labelled populations of $n$ orders is $2^n+n2^{n-1}$. At twelve orders this gives 28,672. The executable before this change exhausted its 512-state search. The new comparison checks the three notice states against three offers, giving nine transitions. It reuses the result for all three requested population sizes.

The live check starts with order twelve holding the queue. Each edition blocks 35 of the 36 possible next calls and accepts the close from order twelve. Order one can send immediately after the close. This last pair of calls tests why admission still needs the population.

## Which orders still need the old rule?

The [mixed parcel example](../../runtime/tests/composition.py) distinguishes the two warehouses on a new order. For an existing edition the question is whether any order can still take that step. [`CaseClosure.live`](../../Fox/Equivalence/CaseClosure.lean) starts a single search with all distinct saved cases. It checks every successor against the same set. [`Review.substitution`](../../Fox/Migration/Review.lean) needs the set to cover the entire roster. Shared admission still sees all the orders, including duplicate records.

| Saved orders | Result |
| --- | --- |
| 32 completed, split evenly between X and Y | Two distinct states and three offers each suffice. The replacement is eligible. |
| 31 completed and order 32 still open | Offering X with label Y on order 32 changes collection. The whole replacement is withheld. |

This proof assumes the same fixed offers and shared admission rules as the fresh comparison. It covers future calls on that population. Adding another order changes the question.

Run from the repository root with the pinned compiler and Z3.

```sh
lake build vowfox
python3 runtime/tests/composition.py .lake/build/bin/vowfox
```

## When can two calls change places?

Two orders each request a place in the same one-slot queue. Run each against the original population and both commit. Run them in sequence and the first wins. Their indices are distinct, yet the reply to each order depends on which one arrived first.

[`Composition.together`](../../Fox/Equivalence/Admission.lean) is an executable Lean check on a linked population and two typed inputs. It requires both calls to commit from that population. In either serial order, each caller must receive its original observation and both orders must reach the same population. The observation includes the returned case, completion flag, ordered work and pending wake. The host still determines the order in which different callers' work reaches the outside world.

For two distinct cases with fixed offers, no edits, no open inlets and no timers, the checker runs each cascade once. Write $c_x$ and $c_y$ for the proposed records. Replace both cases and check all capacities on the resulting population. Each cascade still sees its original case after the other call. [`committed_iff`](../../Fox/Equivalence/Locality.lean) isolates the one remaining dependency, admission to the new population. The two array updates commute. Consequently the capacity check is both necessary and sufficient for this pair.

In other cases the checker runs both continuations. Two participants can update different parts of the same case and leave identical final records in either order. The second caller sees the first update in its own reply. That difference is enough to reject independence.

The [tests](../../tests/ProofTests/Components.lean) also give three orders two slots. All three pairs pass at the initial snapshot. After one order takes a slot the remaining pair fails. A result for one pair at one snapshot cannot authorise an entire group, a database write or a later retry.
