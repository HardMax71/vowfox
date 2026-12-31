# How many states does a relay need?

One purchase causes several deliveries. A separate comparison at each recipient may forget that the parcel and label came from the same purchase. A complete case graph retains that information at the cost of multiplying in every unrelated desk's states.

[The component checker](../../../Fox/Equivalence/Components.lean) groups connected participants. For each fixed offer it compares the queue in order and checks that every delivery stays inside the proposed group. All groups share the existing search budgets. The ordinary population check still enforces shared capacity and exclusions. `Components.fromFresh` covers each submitted order of calls. Changing the order can change the winner of the last seat.

In [the executable test](../../../runtime/tests/components.py), Sale, Relay and Pack in the [relay flow](paired/via-relay.fox) have three boundary states. Eight other desks have two each. There are 768 full combinations, beyond the 512-state search budget. The component proof uses 19 states and 22 transitions. Allowing a mixed parcel and label produces a difference on the first purchase. A separate one-bench test exercises both arrival orders.

This path requires matching participant order, links, offers and admission rules, concrete nonnegative fields and empty undo stacks at the boundaries. It excludes timers, edits and open inputs. Each local walk allows up to 256 deliveries. When the check cannot establish a result, Vowfox can still try a whole case comparison or replay.

```sh
lake build vowfox
lake test -- components
python3 runtime/tests/components.py .lake/build/bin/vowfox
```
