---
title: Field types and pricing policies
sidebar:
  label: Fields and pricing policies
  order: 2
---

A shop quotes a shipping lane when the cart submits an order. An express order always takes the priority lane. A regular order qualifies at 100.00 or more. The [pricing process](../../../examples/rates/before.fox) saves the price and the lane together so a second submission cannot change the quote.

## How does a shop choose a shipping lane?

The cart supplies a `Tier` and a two-place `Price`. The policy returns a `Lane`.

```fox
policy route(tier: Tier, price: Price) -> Lane {
  when tier == Express or price >= 100.00 -> Priority
  else -> Standard
}
```

[Shipping policy](../../playground.md?example=before "when tier == Express or price")

Call it with `route(tier, price)`. A policy reads its parameters and can call an earlier policy. The first true condition wins. Supply an `else` result or use `match` with exactly one arm for every label. The [membership example](../../../examples/membership.fox) uses `match` to give free members basic access and paid members Plus access. Only the paid plan starts billing. In a contract covering several routes, narrow the premise with `state is Account and event is Desk.Leave`.

Use `100.00` for a two-place price. Fox rejects `100` and `100.0` in that position. Use separate types for different currencies. Two amounts with the same scale can still have different types. For a percentage, [divide and round in the rule](#can-a-rule-work-out-a-3-fee). A converted amount has to arrive ready. A rule can only multiply or divide by a number written in the file, and the result keeps the type of the amount.

Fox checks every argument before expanding a policy call. Suppose `allow(n, limit)` currently uses only `limit`. The caller must still supply an `n` of the declared type. If two states store `n` as `Count` and `Cost`, they cannot share a call to `allow(state.n, event.limit)`, even if the types have identical bounds. Split the handlers or pass a field they share.

[See how the compiler compares decimals](../semantics/index.md#why-a-decimal-threshold-is-exact).

## Can a rule work out a 3% fee?

A shop keeps 3% of every payment, rounded down to the cent. The [fee process](../../../examples/fees.fox) works out the fee and posts it with the payment.

```fox
start Checkout.Charge(amount) {
  -> Posted emit Ledger.Post(amount, fee = round_down(amount * 3 / 100))
}
```

[A 3% fee](../../playground.md?example=fees "fee = round_down")

On a payment of 10.50 the exact fee is 0.315, so the rule posts 0.31. If another system sends the fee, compare it in the rule with `when fee == round_down(amount * 3 / 100)`.

A division needs one of three roundings. They round to the last digit of the type, and for a price that's the cent.

| Rounding | 3.2 cents | 3.5 cents | -3.5 cents |
| --- | --- | --- | --- |
| `round_down` | 3 | 3 | -4 |
| `round_up` | 4 | 4 | -3 |
| `round_half_up` | 3 | 4 | -3 |

An intermediate value can be negative even when the amount and the final fee are positive. In `1.00 + round_down((amount - 5.00) * 3 / 100)`, a payment of 4.50 gives an adjustment of −1.5 cents. Rounding down gives −2 cents and a fee of 0.98. Rounding up gives −1 cent and a fee of 0.99. Nearest rounding breaks ties towards positive infinity, so it also gives 0.99.

These are the rules for the development version after v0.5.0. Earlier versions rounded negative values towards zero for `round_down`, away from zero for `round_up` and away from zero on ties for `round_half_up`. Review policies with discounts, credits or reversals before upgrading.

The division goes last inside the brackets, and the number after `/` is a whole number above zero written in the file. The result has the same type as the amount. A rate can't arrive with the event. If the rate depends on the customer, use a choice type and a policy with `match`, with one rate per choice.

Rounding the parts isn't the same as rounding the sum. With `round_down`, 3% of 1.00 is 0.03, but 0.33 and 0.67 give 0.00 and 0.02.

## Choose the facts a rule can use

| Declaration | Allowed values and operations |
| --- | --- |
| `key Account` | Copy an identity or test whether two identities are equal. Examples can use a quoted key such as `"customer-42"`. |
| `type Cents = Int[1..50000]` | Whole amounts from 1 through 50,000 inclusive. Both bounds must be nonnegative and below $$2^{31}$$. |
| `type Price = decimal[0.01..999.99]` | Exact prices with two fractional digits. Both bounds need the same scale. The upper bound in minor units must be below $$2^{31}$$. |
| `type Tier = Regular | Express` | Choose one label. Labels must be unique across choice types. |
| `type Choice = optional[Score]` | Hold one score or leave it absent. |
| `type Entries = sequence[Score,2]` | Keep at most two scores in order. Duplicates are allowed. |
| `allowed: Bool` | Store a flag. Use `true` or `false` in an example and `when state.allowed` in a rule. |
| `type Voters = set[Person,2]` | Save up to two distinct keys of type `Person` in a state. |
| `instant Time` | Milliseconds since the Unix epoch, from 0 through $$2^{63}-1$$. Copy and compare values such as `9000ms`. |

A price and a count can have the same bounds and still be different types. Give them different names. Two processes that need the same type can import it from a [library](../../../examples/dispatch/types.fox). An alias keeps the original type's identity. Keep the library and the importing modules in the same directory and import the types used in selected message fields.

A Boolean field accepts a predicate such as `allowed = not event.blocked`. Keep Boolean field and binding names distinct from names used for other types in the same process. In a process with flags the compiler reserves `FoxBoolean`. The generated library and recovered rules use that type with 0 for false and 1 for true.

## Arithmetic and precedence

Vowfox uses exact integer arithmetic. Use `+`, `-`, multiplication by a nonnegative integer literal and [division with a rounding](#can-a-rule-work-out-a-3-fee). The result must fit the declared range when you save or emit it. An intermediate result can lie outside that range. Write `0` or digits with no leading zero.

Read expressions in this order, starting with the strongest binding. Parentheses and field access come first, then multiplication, addition and subtraction, one comparison, `not`, `and`, `or` and `implies`. Subtraction groups to the left and implication to the right. Comparisons are `==`, `!=`, `<`, `<=`, `>` and `>=`. Only numbers and instants have an order. Compare an instant literal with a typed field.

To choose a value inside a rule, write `(if state.count == 0 then event.first else event.second)`. Both arms must have compatible value types.

For collections, see [queues, optional values and sets](collections.md).
