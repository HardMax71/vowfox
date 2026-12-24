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

A [flow](verification.md#what-does-a-flow-check-cover) uses a finite graph for the requested number of cases. Each edge represents a successful batch. A node with no outgoing edge repeats itself for the purpose of temporal formulas. Flow checks assume no fairness.

Does every path finish? To check `AF(finished)`, start with the set \(F\) of finished nodes. Add a node once all its successors belong to the set.

$$
X_0 = F,\qquad
X_{n+1} = X_n \cup \{s \mid \operatorname{succ}(s) \subseteq X_n\}
$$

Stop when the set stops growing. The initial node must belong to it. An unfinished node with a self-loop and an exit to a finished node stays outside forever. One path finishes, so `EF(finished)` holds. Another can loop forever, so `AF(finished)` fails. [Fox.CTL](../Fox/Flow/CTL.lean) proves the connection between this computation and paths through the graph.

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
