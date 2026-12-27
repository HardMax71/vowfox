---
title: Checking one decision
sidebar:
  label: Check one decision
  order: 2
---

The inspector passes a returned item. For a $50 claim at a $50 limit, [the shop](../../../../examples/refund.vow) must save the full amount for a manager and request no payment. Sending a $50 payment and saving the claim for review would still violate the contract.

## What one decision must satisfy

A route pairs a prior stage with an event. The refund file has four saved stages plus the fresh case. Five possible inputs give 25 routes. A refusal counts as an answer.

For one route, let $$x$$ stand for the saved and incoming fields. Write $$D(x)$$ for their type constraints. Branch $$i$$ has a guard $$G_i(x)$$ and an [answer](../../../../Fox/Semantics.lean) $$A_i(x)$$. A commit saves a record and requests work in order. A refusal keeps the record and requests nothing.

For a passing inspection, $$x=(a,L)$$ contains the amount $$a$$ and limit $$L$$ in cents. The payment guard tests $$a < L$$. The review branch takes the remaining inputs, including $$a=L$$.

The [compiler](../../../../Fox/Decision/Obligations.lean) generates several queries per route. Each row asks whether some $$x$$ satisfies the formula. The table leaves out the argument $$x$$ where it's clear.

| Query | Formula | Expected |
| --- | --- | --- |
| Can an explicit branch run? | $$D \land G_i$$ | `sat` |
| Can every guard be false? | $$D \land \neg\bigvee_i G_i$$ | `unsat` |
| Can two branches overlap? | $$D \land G_i \land G_j,\; i \ne j$$ | `unsat` |
| Can a commit save or emit an out-of-range value? | $$D \land G_i \land \neg\operatorname{safe}(A_i)$$ | `unsat` |
| Can a contract apply and fail? | $$D \land G_i \land P \land \neg Q(x,A_i)$$ | `unsat` |
| Can a valid record become invalid? | $$D \land G_i \land I(s) \land \neg I(t)$$ | `unsat` |

The contract's premise $$P$$ selects the inputs it covers. Its requirement $$Q$$ tests the answer. In the last row $$I$$ is the invariant, $$s$$ the prior record and $$t$$ the proposed record. An ordinary contract applies even to old records that violate today's invariant. Add `within valid` to include $$I(s)$$ in the premise.

Excluding gaps and overlaps gives exactly one enabled branch for every typed input. Two guards still conflict if both give the same answer. The compiler also checks that each state can satisfy its invariants, at least one opening can commit and each named step contract has an applicable input somewhere among its routes.

## Which decisions have a requirement?

A process can give a unique answer even if nobody specified the amount to pay. With `contracts complete`, the compiler looks for an input that no exact contract covers. For the premises $$P_j$$ of exact contracts on a route, the following query must be unsatisfiable.

$$
\exists x.\quad D(x) \land \neg\bigvee_j P_j(x)
$$

The [coverage report](../verification/checks/results.md#read-the-result) distinguishes partial requirements from missing ones. The fallback counts only on routes where it applies.

[Work through the equality mistake](index.md#from-a-rule-to-a-counterexample) or [check a sequence of approvals](histories.md).
