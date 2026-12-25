# How verification works

A shop requires approval for refunds of $50 or more. Vowfox looks for a claim that would go straight to payment despite that requirement.

## From a rule to a counterexample

The [refund process](../examples/refund.vow) saves the limit when the shop opens the claim. After inspection it compares the amount with that saved limit.

```fox
on Inspector.Passed {
  when amount < limit -> Requested emit Refunds.Pay(amount)
  else -> Review(amount)
}
```

The contract specifies what the shop expects. At or above the limit, the process must save the original amount for review and request no work.

```fox
contract RequireReview {
  in Pending on Inspector.Passed
  when state.amount >= state.limit
  must commit Review(amount = state.amount) requests exactly []
}
```

Both fields have type `Cents`. The domain \(D\) restricts the amount \(a\) and limit \(L\) to whole cents.

$$
D(a,L) \equiv 1 \le a \le 50000 \land 1 \le L \le 50000
$$

The payment branch would violate the contract whenever its guard and the contract's condition both hold. Can Z3 find such a pair?

$$
\exists a,L.\quad D(a,L) \land a < L \land a \ge L
$$

No. The comparisons contradict each other, so Z3 returns `unsat`. Now [change the guard](../docs/content/get-started.md#try-it) to `amount <= limit` and leave the contract alone.

$$
\exists a,L.\quad D(a,L) \land a \le L \land a \ge L
$$

This time Z3 returns `sat`. Any pair with \(a=L\) in the allowed range works. The one-cent counterexample and the $50 refund expose the same error.

To see the original query, [save the output](verification.md#run-a-check) and find `Pending / Inspector.Passed line 16 contract RequireReview` in Shop_Returns.smt2. The script declares integer constants for the fields. Z3 tries to assign values to them.

## Why a decimal threshold is exact

The [pricing rule](../examples/rates/before.vow) compares a price with `100.00`. Lean's `JsonNumber` stores a mantissa and a decimal exponent. At scale \(s\), the integer \(u\) denotes the rational number \(u / 10^s\). The threshold therefore becomes \(10000\) in the solver query.

$$
\frac{u}{10^s} < \frac{v}{10^s} \iff u < v
$$

The [decimal lemmas](../Fox/Decision/Decimal.lean) use Lean's `Rat` library to prove this equivalence and the corresponding equations for addition, subtraction and multiplication by a whole number. The [type checker](../Fox/Decision/Scalar.lean) checks the declared scale and the names of the types before lowering the rule. Z3 and the generated code use integers throughout.

## What one decision must satisfy

A route pairs a prior stage with an event. The refund file has four saved stages plus the fresh case. Five possible inputs give 25 routes. A refusal counts as an answer.

For one route, let \(x\) stand for the saved and incoming fields. Write \(D(x)\) for their type constraints. Branch \(i\) has a guard \(G_i(x)\) and an [answer](../Fox/Semantics.lean) \(A_i(x)\). A commit saves a record and requests work in order. A refusal keeps the record and requests nothing.

The [compiler](../Fox/Decision/Obligations.lean) generates several queries per route. Each row asks whether some \(x\) satisfies the formula. The table leaves out the argument \(x\) where it's clear.

| Query | Formula | Expected |
| --- | --- | --- |
| Can an explicit branch run? | \(D \land G_i\) | `sat` |
| Can every guard be false? | \(D \land \neg\bigvee_i G_i\) | `unsat` |
| Can two branches overlap? | \(D \land G_i \land G_j,\; i \ne j\) | `unsat` |
| Can a commit save or emit an out-of-range value? | \(D \land G_i \land \neg\operatorname{safe}(A_i)\) | `unsat` |
| Can a contract apply and fail? | \(D \land G_i \land P \land \neg Q(x,A_i)\) | `unsat` |
| Can a valid record become invalid? | \(D \land G_i \land I(s) \land \neg I(t)\) | `unsat` |

The contract's premise \(P\) selects the inputs it covers. Its requirement \(Q\) tests the answer. In the last row \(I\) is the invariant, \(s\) the prior record and \(t\) the proposed record. An ordinary contract applies even to old records that violate today's invariant. Add `within valid` to include \(I(s)\) in the premise.

Excluding gaps and overlaps gives exactly one enabled branch for every typed input. Two guards still conflict if both give the same answer. The compiler also checks that each state can satisfy its invariants, at least one opening can commit and each named step contract has an applicable input somewhere among its routes.

A process can give a unique answer even if nobody specified the amount to pay. With `contracts complete`, the compiler looks for an input that no exact contract covers. For the premises \(P_j\) of exact contracts on a route, the following query must be unsatisfiable.

$$
\exists x.\quad D(x) \land \neg\bigvee_j P_j(x)
$$

The [coverage report](verification.md#read-the-result) distinguishes partial requirements from missing ones. The fallback counts only on routes where it applies.

## One payment per claim

A valid record can still be unreachable. The [cover](language.md#can-this-case-happen) named `AtLimit` asks for one sequence starting with a fresh claim. Opening the claim with equal amounts and passing inspection gives a witness.

A limit of one payment request per claim has to hold for every permitted history. Let \(N(h)\) count all occurrences of `Refunds.Pay` in history \(h\), even duplicates in one decision.

$$
\forall h \in \mathcal{H}.\quad N(h) \le 1
$$

For this process, give a fresh claim one payment to spend. The allowance \(B\) stays at one during inspection and review. It drops to zero when the shop requests payment or declines the refund.

Each transition from \(s\) to \(t\) that requests \(k\) payments must satisfy

$$
k + B(t) \le B(s).
$$

Add the inequalities along any history. The intermediate allowances cancel, so the total number of requests plus the final allowance can't exceed one. The final allowance is nonnegative.

Vowfox can also [explore histories](../Fox/History/Paths.lean) directly and [check the request count](../Fox/History/Checks.lean) along each path. [Undo and journal edits](../Fox/History/Cycle/Projection.lean) need a separate argument because restoring a record can increase a counter without retracting any work already sent.

### Numbered attempts

Consider the warehouse requests in [Fulfillment](../examples/replay/fulfillment.vow). While packing, a saved attempt number of 2 means the shop can still send request 2. While cancelling, the same number means the shop has already sent it. Moving to human review leaves the cancellation pending.

For a key component in \([L,H]\), number its possible values from 1 to \(C=H-L+1\). Let \(B(s)\) bound the numbers issued so far. It starts at zero. For a saved field \(x\), the checker tries \(x-L+1\) while the exchange is pending and \(x-L\) otherwise. A stage that drops the field gets the full bound \(C\).

For each commit from \(s\) to \(t\) that sends one request with number \(j\), the checker asks whether the guard guarantees

$$
B(s) < j \le B(t) \le C.
$$

Without a send it requires \(B(s) \le B(t) \le C\). The [Lean proof](../Fox/History/Cycle/Attempts.lean) shows by induction that every earlier number is smaller than the new one and the request count stays at most \(C\). Skipping numbers is safe. A per-case limit below \(C\) needs another argument.

The checker tries the first bounded numeric component of the exchange key. This argument covers ordinary commits and expiries with at most one send on that exchange per step. If a local inequality fails, [certificate replay](../Fox/History/Cycle/Induction.lean) requires the full direct search. A local failure alone could describe an unreachable record.

## Delivery after a crash

For one sender and case, replay the commands from the initial store. Let \(W\) be the ordered requests that [`Delivery.requests`](../Fox/Application/Delivery.lean) builds from the resulting batches. Each request carries the revision, its position in that turn and the encoded payload. Revisions start at one and advance even on a turn with no requests. Positions start at zero in each turn.

The sender has recorded acknowledgements for \(d\) requests. A receiver can save a request just before the sender crashes. On restart, the receiver may have one extra receipt.

Given \(r\) receipts from the same point in time, [`Delivery.reconcile`](../Fox/Application/Delivery.lean) checks

$$
r \in \{d,d+1\},\qquad r \le |W|,\qquad
\operatorname{requests}(\mathrm{receipts}) = W[0:r].
$$

For a deterministic receiver update \(f\) and initial state \(s_0\), [`Delivery.reconcile_sound`](../Fox/Application/Delivery.lean) gives the checked state

$$
s_r = \operatorname{foldl}(f,s_0,W[0:r]).
$$

The generated theorem `deliveryVerified` relates this result to the first \(r\) requests in the replayed outbox. The checker compares the encoding of each intermediate state with its saved snapshot. Use encodings that distinguish every payload and state the receiver needs to tell apart.

For several requests in flight, let \(s\) be the number sent. [`Delivery.resume`](../Fox/Application/Delivery.lean) checks \(d \le r \le s \le |W|\) and the same prefix and snapshot conditions. It restores the receiver's state and duplicate checks, advances the acknowledgement count to \(r\), and returns \(W[r:]\) for delivery. For example, if the sender sent three requests and recorded no acknowledgements, two valid receipts leave one request to retry. A gap or a reordered receipt fails the check.

Two identical payloads at different positions both count. A retry of the same ID and payload counts once while the receiver retains its receipt. The theorem `Delivery.retry` allows any number of intervening accepted deliveries. These results concern the recorded updates. Eventual delivery depends on the workers and the receiving service.

## Time and progress

The [support process](../examples/support.vow) waits five minutes for an AI answer. Let \(a\) be the time since stage entry and \(d\) the delay, both in milliseconds. The [timer](../Fox/Timed.lean) expires when \(a > d\).

At 300,000 ms a confident reply still wins. At 300,001 ms the host processes expiry first. It assigns the ticket to a person and then refuses the late reply. Both decisions belong to the same turn.

Leaving the waiting stage depends on timer delivery. Requesting a reply after escalation also depends on a person answering. The [progress check](verification.md#will-a-customer-get-an-answer) records both assumptions.

A [flow](verification.md#what-does-a-flow-check-cover) can use a finite graph for the requested population or a [smaller one](#how-many-cases-does-a-check-need) that preserves the answer. Each edge represents a successful batch. A node with no outgoing edge repeats itself for the purpose of temporal formulas. Flow checks assume no fairness.

Does every path finish? To check `AF(finished)`, start with the set \(F\) of finished nodes. Add a node once all its successors belong to the set.

$$
X_0 = F,\qquad
X_{n+1} = X_n \cup \{s \mid \operatorname{succ}(s) \subseteq X_n\}
$$

Stop when the set stops growing. The initial node must belong to it. An unfinished node with a self-loop and an exit to a finished node stays outside forever. One path finishes, so `EF(finished)` holds. Another can loop forever, so `AF(finished)` fails. [Fox.CTL](../Fox/Flow/CTL.lean) proves the connection between this computation and paths through the graph.

### Clock zones

In [three reviews](../examples/reviews.vow), each timer runs for five minutes. Storing the age of every ticket separately would give a different configuration for every millisecond. A **zone** describes a set of possible ages. For example, let \(x\) and \(y\) be the ages of two reviews with five- and ten-minute deadlines. Both are still on time and the first has been running at most two minutes longer than the second when

$$
0 \le x \le 300000,\qquad 0 \le y \le 600000,\qquad x-y \le 120000.
$$

A difference bound matrix stores inequalities of the form \(x_i-x_j \le c\). The reference clock \(x_0\) stays at zero. Adding the same delay to two running clocks leaves their difference unchanged. Entering a new stage resets its clock. A decision that stays in the same stage keeps its age.

For a population of \(k\) cases the checker stores a union of [products of zones](../Fox/Flow/Zone/Product.lean). A product \(Z_1 \times \cdots \times Z_k\) contains a population when each case's ages satisfy the bounds in its own zone. All clock ages are nonnegative. A batch in case \(i\) advances only the clocks in \(Z_i\). The [scheduler](../Fox/Flow/Zone/Dispatch.lean) checks all cases before allowing that delay.

The checker works backward from the assertion. For a set \(X\), it finds every valuation from which one successful batch can reach \(X\). A pending expiry forces zero delay in the first case with overdue work. Otherwise the chosen case can advance up to the last pending deadline's first overdue millisecond. Within that case, the timer with the greatest positive lag goes first. An earlier declaration wins a tie.

A [batch](../Fox/Flow/Batch.lean) follows links before checking capacity across the population. If a participant leaves a stage and returns to it during the batch, its clock resets. An internal delivery before that reset must still respect the old deadline. Undo stacks and journal credits are part of the control state.

Some combinations of records and ages would cause a failed delivery but cannot occur in a run. Let \(B\) be the states where some permitted attempt would fail. The [safety check](../Fox/Flow/Zone/Safety.lean) starts at \(B\) and adds every predecessor until the set stops growing. If the fresh population belongs to the result, the flow fails, even when it declares no assertions.

For `EX(P)`, one such successor suffices. For `AX(P)`, the checker excludes every valuation with a successor outside \(P\). At a sink it uses the same repeated state as the graph checker. The [temporal proof](../Fox/Flow/Zone/Temporal.lean) connects the resulting fixed points to paths. The [scheduler proof](../Fox/Flow/Zone/Schedule.lean) checks the integer bounds and expiry order. The [host proof](../Fox/Flow/Zone/Bridge.lean) relates each symbolic step to a permitted batch in both directions.

The [Lean implementation](../Fox/Flow/Zone/Matrix.lean) adapts the zone algorithms in Bengtsson and Yi's [Timed Automata, Semantics, Algorithms and Tools](https://uppaal.org/texts/by-lncs04.pdf) to Fox's integer milliseconds. For the original model and implementation, see [UPPAAL's delay and action semantics](https://docs.uppaal.org/language-reference/system-description/semantics/) and [its DBM library](https://github.com/UPPAALModelChecker/UDBM). Vowfox runs these checks in Lean without installing UPPAAL.

### Independent cases

Without a shared capacity, a batch reads and updates records in just one case. A case with overdue work still blocks all other cases. The [scheduler proof](../Fox/Flow/Zone/Independence.lean) shows that at most one case can have overdue work in a reachable population. It also shows how to replay each case's steps in isolation.

The checker represents a group of populations as a [product](../Fox/Flow/Zone/Rectangle.lean) \(X_1 \times \cdots \times X_k\). Each \(X_i\) selects records and clock zones from the same one-case table. Unions of products keep track of alternatives. For example, “exactly one case is waiting” for two cases takes two products, one for each possible waiting case.

Let \(R\) contain the states with no pending expiry. Write \(\operatorname{Reach}_1(X)\) when one case can reach some state in \(X\) from its start. The [reachability theorem](../Fox/Flow/Zone/Reach.lean) gives an exact test for \(k > 0\).

$$
\operatorname{Reach}_k(X_1 \times \cdots \times X_k)
\iff
\exists \ell \in \{1,\ldots,k\},\quad
\operatorname{Reach}_1(X_\ell)
\land \bigwedge_{j \ne \ell}\operatorname{Reach}_1(X_j \cap R).
$$

Run each case except \(\ell\) to its target with no expiry pending. Its clocks stay put while the other cases run. Run \(\ell\) last, so it may end with work overdue. Conversely, every reachable population has this form because two cases cannot both have overdue work.

The [search](../Fox/Flow/Zone/Search.lean) applies this test to each product for an outer `EF` and looks for a reachable counterexample for an outer `AG`. To establish local reachability, it first tries an incoming event and, if needed, the earliest expiry. Lean checks these steps against the host rules. If the short search misses, the checker computes the backward fixed point.

For `possible(deadlock)`, the checker tries a short sequence of requests and expiries, moving to the next slot when the current one has no successful trial. In [Reviews](../examples/reviews.vow), all three requests can time out. The flow accepts no human answers, so the reviews stay in the queue. Lean checks that at least one case is unfinished and that no slot has a successful next batch. If the sequence misses a deadlock, the usual zone search still runs.

For [nested assertions](../Fox/Flow/Zone/Composition.lean), each backward step selects one case to act and requires every other case to have no pending expiry. A shared capacity requires a joint table because one case's records can prevent another case from starting.

### How many cases does a check need?

The [cutoff theorem](../Fox/Flow/Zone/Cutoff.lean) applies to both independent and shared cases. A fresh case must hold no resources. Let \(n\) be the declared population, \(r\) the number of distinct case indices in the assertion, and \(C\) the largest capacity (zero when there are no limits). For indexed reachability, safety and first-step checks, the search uses

$$
k=\min(n,\max(r+d,b)),\qquad
b=\begin{cases}
C+1 & \text{if the model admits expiry inputs},\\
1 & \text{otherwise}.
\end{cases}
$$

The extra slot \(d\) is one for a supported outer `AX` or `EX` and zero otherwise. The batch bound \(b\) covers errors anywhere in the population. If a timer would exceed a limit \(c\), keep its case and the other holders of that resource. Each holder accounts for at least one unit, so there are at most \(c\) others before the step. The [batch proof](../Fox/Flow/Zone/Blockers.lean) preserves that failure even if the assertion mentions none of those cases. An ordinary request that exceeds capacity is simply refused. Without timers, one selected case suffices to expose a batch error.

In the [million-case version of Shared](verification.md#what-if-many-cases-share-an-agent), naming cases 1,000,000 and 2 gives \(r=2\). The single agent gives \(C=1\), so \(k=2\). A third distinct case raises \(k\) to three. The timer test is conservative. A timer anywhere in a flow reserves space for the largest capacity, even if its expiry only releases resources.

#### Which paths survive a smaller search?

The [projection](../Fox/Flow/Zone/Projection.lean) deletes steps of cases outside a [selection](../Fox/Flow/Zone/Selection.lean). Each retained step reads the same local records and clocks. Removing other cases can only free capacity. If the scheduler permitted the step before deletion, no other case had an overdue timer. Conversely, replay the steps at their original indices and leave the other cases fresh.

The [path proof](../Fox/Flow/Zone/Simulation.lean) keeps a finite witness for `EF` or `EU`. The target still holds at the end, and every retained earlier state still satisfies the condition of `EU`. The same argument preserves a violation of `AG`. This works recursively for nested existential witnesses and nested universal safety checks over indexed states and indexed `finished`. Negation and the premise of an implication reverse the direction of the proof. At the outer level Boolean operators can combine separately supported paths, such as `EF(P) and AG(Q)`.

In an independent flow without timers, an omitted case can never block another case. The [reverse simulation](../Fox/Flow/Zone/Alternation.lean) works at any intermediate state. This lets `EF`, `AG` and `EU` alternate freely over indexed predicates. For example, `AG(Pack.Waiting[2] implies EF(Pack.Ready[2]))` asks whether a waiting parcel can always be packed.

Removing a step can change the very next state. In [Dispatch](../examples/dispatch/flow.vow), `AX(Pack.Waiting[1] or Pack.Waiting[2])` holds for two cases. It fails for three because case 3 can take the bench first. The [first-step proof](../Fox/Flow/Zone/Next.lean) keeps a spare slot for whichever unnamed case acted. An outer `EX` can then ask for an existential witness, and an outer `AX` can check a safety property.

#### Can everyone finish?

For `possible(finished)`, project a successful run onto a single case. To go back, replay that case to completion in each fresh slot. The [completion proof](../Fox/Flow/Zone/Completion.lean) checks that finished participants release every resource and leave no pending expiry. It also covers `always(not finished)`.

With shared resources, checking what can happen **after** a request needs more information. In [Shared](../examples/shared.vow), dropping the current holder of the agent could let another request start too soon. Let \(S\) be the sum of all capacities. At most \(S\) cases can hold resources at once. The scheduler can also have one case with overdue work.

| Check | Slots needed, up to \(n\) |
| --- | --- |
| `possible(deadlock)` or `always(not deadlock)` | \(S+1\) |
| `AG(EF(finished))` | \(S+1\) |
| `AG(P implies EF(Q))` or `AG(EF(Q))` over indexed states | \(r+S+1\) |
| `AF(P)`, `EG(P)` or `AU(P,Q)` over indexed states | \(r+S+1\) |
| `AF(finished)` or `EG(not finished)` | \(S+2\) |

An indexed state test can combine participant states and indexed `finished` with Boolean operators. The [selection proof](../Fox/Flow/Zone/Support.lean) reserves the named cases and enough places to add every current holder and one more case. The [response proof](../Fox/Flow/Zone/Response.lean) can then project a request into the smaller population and replay a possible answer in the larger one. A simpler check takes precedence when it gives a smaller bound.

For [deadlock](../Fox/Flow/Zone/Deadlock.lean), keep the overdue case if there is one. Otherwise keep an unfinished case along with the holders. Starting extra fresh cases could introduce new work. To fill spare slots, first replay a reachable case that holds no resource and has no overdue timer. After replaying the holders, the extra copies have the same records and face the same resource limits as the original. None can move.

For `AG(EF(finished))`, start at an arbitrary reachable state. The [continuation proof](../Fox/Flow/Zone/Continuation.lean) finds a path that finishes the holders and at least one unfinished case. It leaves all omitted cases unchanged. Repeat until everyone has finished. The global checks require finished cases to release their resources and have no timer.

#### Must every path finish?

A worker can have a way to finish and still loop forever. For example, a desk might accept an update that leaves the record unchanged. Repeating that update can keep a different case waiting indefinitely. `AG(EF(finished))` can hold while `AF(finished)` fails.

The [progress proof](../Fox/Flow/Zone/Progress.lean) splits a failed guarantee into two possibilities. A run can reach a sink, or it can execute infinitely many successful batches. In a finite population, at least one case acts infinitely often in the second situation. Keep that case even when none of its steps change a record. For global completion, a fresh spare slot keeps the population unfinished while the checker replays the path. At a sink it retains an unfinished case that cannot move even if other cases continue.

The [path proof](../Fox/Flow/Zone/Paths.lean) also checks strong until. A violation of `AU(P,Q)` either avoids `Q` forever or breaks `P` before the first `Q`. Neither argument assumes fairness.

The [compiler](../Fox/Flow.lean) computes the bound for each assertion before constructing graphs or clock zones. It renumbers selected indices in `searchClaims`. Assertions that need the same population size share a table. Lean transfers `hostVerified` and `batchesTotal` to the original population. Checks outside these forms, such as `AX(AX(P))` or `AF(AG(P))`, keep the full population.

### Shared capacity and symmetry

In [Shared](../examples/shared.vow), the capacity limit counts how many requests use the agent. Swapping two cases preserves that count. An assertion about case 2 can still change if the swap moves case 2. For each joint table, the checker fixes the indices mentioned in the queries that use it, including inside nested path formulas.

Let \(I\) be those indices. A [permutation](../Fox/Flow/Zone/Permutation.lean) \(\pi\) maps each position in a representative row back to its original position. For records \(p\) and clock valuations \(v\), the reordered population satisfies

$$
\pi(i)=i \quad (i \in I),\qquad
p'_j=p_{\pi(j)},\qquad v'_j=v_{\pi(j)}.
$$

The checker sorts the remaining cases by their records, including undo stacks and journal credits. It stores the permutation on the transition. When working backward, it maps the destination's clock constraints to the original positions before applying resets. Two cases with identical records may have different ages. The checker computes their decision once and keeps separate transitions and clock constraints.

The scheduler processes the first case with overdue work. This rule would make the case order observable if two cases could be overdue at once. Only one case advances at a time, and an overdue case blocks the others. The [step proof](../Fox/Flow/Zone/Symmetry.lean) uses that invariant to match successful batches, refusals and failures in both orders. The [temporal proof](../Fox/Flow/Zone/Orbit.lean) covers every assertion whose case indices belong to \(I\). Lean checks each permutation and reconstructs the transitions for every position when validating the table.

An outer `EF` asks whether the initial population can reach the target. The [backward search](../Fox/Flow/Zone/Search.lean) stops as soon as its growing set contains that initial population. For `AG`, the same test searches for a counterexample. To rule out a path, the set must stop growing. Nested formulas still need their complete sets because a surrounding formula may inspect other populations.

## What Lean checks

`check` evaluates the assignments [Z3](../Fox/Check/Solver.lean) returns and relies on Z3 to exclude counterexamples. With `prove`, Lean reconstructs the obligations from the embedded source and checks the evidence for each one. The [certificate guide](verification.md#what-does-lean-prove) lists the theorems to inspect.

For a supported process \(p\), the [code generator](verification.md#generate-and-recover-a-decision) produces a Lean decision function. The [reader](../Fox/Application/Extract.lean) recovers the canonical rules and declarations. Layout and local binding names can change.

$$
\operatorname{extract}(\operatorname{generate}(p)) = \operatorname{normalize}(p)
$$

The [roundtrip theorem](../Fox/Application.lean) proves this equality for every successful process generation. Both recovery and normalization must succeed. To establish what the code does, Lean compares the emitted function with the source decision on every typed record \(s\) and event \(e\).

$$
\operatorname{runCase}(s,e) = \operatorname{some}(\operatorname{decide}_p(s,e))
$$

The generated theorem `runEncoded` compares the executable constructors with the records used for verification. Write \(C\) for the corresponding encoding of a state, event or answer.

$$
\operatorname{decideStep}(p,C(s),C(e))=\operatorname{ok}(a)
\iff \exists d.\ \operatorname{runCase}(s,e)=\operatorname{some}(d)\land C(d)=a
$$

The answers must agree down to the refusal reason or the saved fields and ordered requests. For timed processes Lean also checks the results of a whole turn. The host still has to authenticate messages and store the decision with its requests. Delivery remains the host's responsibility.
