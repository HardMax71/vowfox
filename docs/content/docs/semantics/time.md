---
title: Deadlines and paths
sidebar:
  label: Time and clock zones
  order: 5
---

A customer asks for help. If the AI agent stays silent, the support desk assigns the ticket to a person. The customer cares about receiving a reply. What does the five-minute deadline actually guarantee?

## Time and progress

The [support process](../../../examples/support.fox) waits five minutes for an AI answer. Let $$a$$ be the time since stage entry and $$d$$ the delay, both in milliseconds. The [timer](../../../../Fox/Timed.lean) expires when $$a > d$$.

At 300,000 ms a confident reply still wins. At 300,001 ms the host processes expiry first. It assigns the ticket to a person and then refuses the late reply. Both decisions belong to the same turn.

Leaving the waiting stage depends on timer delivery. Requesting a reply after escalation also depends on a person answering. The [progress check](../verification/checks/progress.md#will-a-customer-get-an-answer) records both assumptions.

## When the age is uncertain

In a source build after v0.3.1 an ordinary timed request can supply an inclusive `ageRangeMs` instead of `ageMs`. At a five-minute deadline, ages from 299,997 through 300,000 ms are all timely. A same-stage retry leaves between one and four milliseconds. Ages 300,000 through 300,001 ms straddle expiry. The evaluator withholds the turn until the caller supplies better evidence. It does not infer when the event occurred from a later poll.

The [interval proof](../../../../Fox/Application/ClockWindow.lean) covers the ordered answers, work and saved frame. It assumes the true age lies in the supplied interval. Suppose the reading can lag the true age by at most 2 ms or lead it by at most 3 ms, with all errors possible. The earliest safe alarm is a reading of 300,004 ms. It is compulsory at a true age of 300,006 ms or more. The five milliseconds of slack exclude scheduler latency. A bound on the disagreement of two clocks alone gives no bound on their common drift from real time.

## Can a case stay open forever?

In [Reservations](../../../examples/reservations.fox) the owner opens a budget of four, reserves two units and undoes the reservation. The owner can publish at any time after opening. They can also keep reserving and undoing forever.

A [flow](../verification/flow-checks/flows.md#what-does-a-flow-check-cover) can use a finite graph for the requested population or a [smaller one](cutoffs.md#how-many-cases-does-a-check-need) that preserves the answer. Each edge represents a successful batch. A node with no outgoing edge repeats itself for the purpose of temporal formulas. Flow checks assume no fairness.

Does every path finish? To check `AF(finished)`, start with the set $$F$$ of finished nodes. Add a node once all its successors belong to the set.

$$
X_0 = F,\qquad
X_{n+1} = X_n \cup \{s \mid \operatorname{succ}(s) \subseteq X_n\}
$$

Stop when the set stops growing. The initial node must belong to it. An unfinished node with a self-loop and an exit to a finished node stays outside forever. One path finishes, so `EF(finished)` holds. Another can loop forever, so `AF(finished)` fails. [Fox.CTL](../../../../Fox/Flow/CTL.lean) proves the connection between this computation and paths through the graph.

## Clock zones

In [three reviews](../../../examples/reviews.fox), each timer runs for five minutes. Storing the age of every ticket separately would give a different configuration for every millisecond. A **zone** describes a set of possible ages. To see how two different deadlines would work, let $$x$$ and $$y$$ be the ages of two reviews with five- and ten-minute deadlines. Both are still on time and the first has been running at most two minutes longer than the second when

$$
\begin{gathered}
0 \le x \le 300000,\qquad 0 \le y \le 600000, \\
x-y \le 120000.
\end{gathered}
$$

A difference bound matrix stores inequalities of the form $$x_i-x_j \le c$$. The reference clock $$x_0$$ stays at zero. Adding the same delay to two running clocks leaves their difference unchanged. Entering a new stage resets its clock. A decision that stays in the same stage keeps its age.

For a population of $$k$$ cases the checker stores a union of [products of zones](../../../../Fox/Flow/Zone/Product.lean). A product $$Z_1 \times \cdots \times Z_k$$ contains a population when each case's ages satisfy the bounds in its own zone. All clock ages are nonnegative. A batch in case $$i$$ advances only the clocks in $$Z_i$$. The [scheduler](../../../../Fox/Flow/Zone/Dispatch.lean) checks all cases before allowing that delay.

## Check the possible next steps

The checker works backward from the assertion. For a set $$X$$, it finds every valuation from which one successful batch can reach $$X$$. A pending expiry forces zero delay in the first case with overdue work. Otherwise the chosen case can advance up to the last pending deadline's first overdue millisecond. Within that case, the timer with the greatest positive lag goes first. An earlier declaration wins a tie.

A [batch](../../../../Fox/Flow/Batch.lean) follows links before checking capacity across the population. If a participant leaves a stage and returns to it during the batch, its clock resets. An internal delivery before that reset must still respect the old deadline. Undo stacks and journal credits are part of the control state.

Some combinations of records and ages would cause a failed delivery but cannot occur in a run. Let $$B$$ be the states where some permitted attempt would fail. The [safety check](../../../../Fox/Flow/Zone/Safety.lean) starts at $$B$$ and adds every predecessor until the set stops growing. If the fresh population belongs to the result, the flow fails, even when it declares no assertions.

For `EX(P)`, one such successor suffices. For `AX(P)`, the checker excludes every valuation with a successor outside $$P$$. At a sink it uses the same repeated state as the graph checker. The [temporal proof](../../../../Fox/Flow/Zone/Temporal.lean) connects the resulting fixed points to paths. The [scheduler proof](../../../../Fox/Flow/Zone/Schedule.lean) checks the integer bounds and expiry order. The [host proof](../../../../Fox/Flow/Zone/Bridge.lean) relates each symbolic step to a permitted batch in both directions.

The [Lean implementation](../../../../Fox/Flow/Zone/Matrix.lean) adapts the zone algorithms in Bengtsson and Yi's [Timed Automata, Semantics, Algorithms and Tools](https://uppaal.org/texts/by-lncs04.pdf) to Fox's integer milliseconds. For the original model and implementation, see [UPPAAL's delay and action semantics](https://docs.uppaal.org/language-reference/system-description/semantics/) and [its DBM library](https://github.com/UPPAALModelChecker/UDBM). Vowfox runs these checks in Lean without installing UPPAAL.

[Run the three-ticket example](../verification/flow-checks/shared.md) or [see how independent cases combine](independent.md).
