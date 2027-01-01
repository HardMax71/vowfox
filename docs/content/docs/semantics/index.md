---
title: How verification works
sidebar:
  label: Find a counterexample
  order: 1
---

A shop sets a $50 limit on a refund claim. At or above that amount, a manager must approve payment after inspection. Vowfox looks for a claim that would go straight to payment despite that requirement.

## From a rule to a counterexample

The [refund process](../../../examples/refund.fox) saves the limit when the shop opens the claim. After inspection it compares the amount with that saved limit.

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

Both fields have type `Cents`. The domain $$D$$ restricts the amount $$a$$ and limit $$L$$ to whole cents.

$$
D(a,L) \equiv 1 \le a \le 50000 \land 1 \le L \le 50000
$$

The payment branch would violate the contract whenever its guard and the contract's condition both hold. Can Z3 find such a pair?

$$
\exists a,L.\quad D(a,L) \land a < L \land a \ge L
$$

No. The comparisons contradict each other, so Z3 returns `unsat`. The **Auto** version requests payment at the limit. Its guard is `amount <= limit`, while the contract still requires review.

[Refund after inspection](../../playground.md?example=refund "when amount < limit")

$$
\exists a,L.\quad D(a,L) \land a \le L \land a \ge L
$$

This time Z3 returns `sat`. Any pair with $$a=L$$ in the allowed range works. The one-cent counterexample and the $50 refund expose the same error.

To see the original query, [save the output](../verification/checks/commands.md#run-a-check) and find `Pending / Inspector.Passed line 16 contract RequireReview` in Shop_Returns.smt2. The script declares integer constants for the fields. Z3 tries to assign values to them.

## Why a decimal threshold is exact

For a regular order, the shop offers standard shipping at 99.99 and priority shipping at 100.00. An express order always takes the priority lane. How does the checker distinguish those two prices?

The [pricing rule](../../../examples/rates/before.fox) compares a price with `100.00`. Lean's `JsonNumber` stores a mantissa and a decimal exponent. At scale $$s$$, the integer $$u$$ denotes the rational number $$u / 10^s$$. The threshold therefore becomes $$10000$$ in the solver query.

$$
\frac{u}{10^s} < \frac{v}{10^s} \iff u < v
$$

The [decimal lemmas](../../../../Fox/Decision/Decimal.lean) relate the stored integers to rational amounts. The [type checker](../../../../Fox/Decision/Scalar.lean) checks the declared scale and the names of the types before lowering the rule. For rounding, the [evaluator](../../../../Fox/Decision/Operator.lean) forms the exact rational quotient and uses Mathlib’s floor, ceiling or [nearest integer](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Round.html#round). The [certificate lemmas](../../../../Fox/Certificate/Simplify.lean) prove the integer formulas used by Z3 for every signed numerator and positive divisor.

[See the queries for one decision](decisions.md) or [follow the payment across a whole claim](histories.md).
