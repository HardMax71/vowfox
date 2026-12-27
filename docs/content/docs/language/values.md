---
title: Field types and pricing policies
sidebar:
  label: Fields and pricing policies
  order: 2
---

A shop quotes a shipping lane when the cart submits an order. An express order always takes the priority lane. A regular order qualifies at 100.00 or more. The [pricing process](../../../../examples/rates/before.vow) saves the price and the lane together so a second submission cannot change the quote.

## How does a shop choose a shipping lane?

The cart supplies a `Tier` and a two-place `Price`. The policy returns a `Lane`.

```fox
policy route(tier: Tier, price: Price) -> Lane {
  when tier == Express or price >= 100.00 -> Priority
  else -> Standard
}
```

[Shipping policy](../../playground.md?example=before "when tier == Express or price")

Call it with `route(tier, price)`. A policy reads its parameters and can call an earlier policy. The first true condition wins. Supply an `else` result or use `match` with exactly one arm for every label. The [membership example](../../../../examples/membership.vow) uses `match` to give free members basic access and paid members Plus access. Only the paid plan starts billing. In a contract covering several routes, narrow the premise with `state is Account and event is Desk.Leave`.

Use `100.00` for a two-place price. Fox rejects `100` and `100.0` in that position. Use separate types for different currencies. Two amounts with the same scale can still have different types. Currency conversion and rounding need an explicit business rule outside this arithmetic.

[See how the compiler compares decimals](../semantics/index.md#why-a-decimal-threshold-is-exact).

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

A price and a count can have the same bounds and still be different types. Give them different names. Two processes that need the same type can import it from a [library](../../../../examples/dispatch/types.vow). An alias keeps the original type's identity. Keep the library and the importing modules in the same directory and import the types used in selected message fields.

A Boolean field accepts a predicate such as `allowed = not event.blocked`. Keep Boolean field and binding names distinct from names used for other types in the same process. In a process with flags the compiler reserves `FoxBoolean`. The generated library and recovered rules use that type with 0 for false and 1 for true.

## Arithmetic and precedence

Vowfox uses exact integer arithmetic. Use `+`, `-` and multiplication by a nonnegative integer literal. The result must fit the declared range when you save or emit it. An intermediate result can lie outside that range. Write `0` or digits with no leading zero.

Read expressions in this order, starting with the strongest binding. Parentheses and field access come first, then multiplication, addition and subtraction, one comparison, `not`, `and`, `or` and `implies`. Subtraction groups to the left and implication to the right. Comparisons are `==`, `!=`, `<`, `<=`, `>` and `>=`. Only numbers and instants have an order. Compare an instant literal with a typed field.

To choose a value inside a rule, write `(if state.count == 0 then event.first else event.second)`. Both arms must have compatible value types.

For collections, see [queues, optional values and sets](collections.md).
