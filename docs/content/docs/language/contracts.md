---
title: Contracts, invariants and examples
sidebar:
  label: Contracts and examples
  order: 5
---

A project owner has reserved 6 units of a 10-unit budget. A reservation of 4 should succeed and leave 10 in use. A reservation of 5 should fail. A rule that accepts the 4 but leaves the total at 6 would still respect the spending limit.

## Say what must happen

In [Budget](../../../examples/budget.fox), the invariant checks the limit. The contract also requires the exact increase and keeps the original limit.

```fox
invariant WithinLimit {
  in Draft
  always state.limit > 0 and state.used <= state.limit
}

contract ReserveExactly within valid {
  in Draft on Owner.Reserve
  when event.units > 0 and event.units <= state.limit - state.used
  must commit to Draft ensuring next.used == state.used + event.units
    and next.limit == state.limit
  requests exactly []
}
```

An `invariant` states what must remain true of saved records. The compiler checks that each state can satisfy its invariants and that decisions from valid records preserve them. An ordinary contract also covers old records that fit the types but break today's invariant. Use `within valid` to limit the premise to valid records.

Use `in fresh` for an opening, `in A | B` for a group of saved states, or `in any` to include both saved and fresh cases. `on any` covers ordinary inputs. Name a timeout separately with `in WaitingForAI after 5min`.

Every selected variant must supply the same type for each `state` or `event` field you read in the premise or outcome. This includes arguments passed to a [policy](values.md). With `in any`, the fresh case rules out reads of saved fields. With `on any`, only source messages determine the available event fields. A timeout has no event fields. To use a field specific to one input, name that input in the selector.

## How much of the decision is specified?

In the [refund process](../../../examples/refund.fox), a manager who approves before inspection gets `OutOfOrder`. The amount stays on the claim and no money goes out. After inspection, approval of a claim in review must request the full amount exactly once. Which parts of these decisions does each requirement protect?

| Requirement | What it protects |
| --- | --- |
| `must reject OutOfOrder` | The exact reason, unchanged record and absence of work. |
| `must commit Requested requests exactly [Refunds.Pay(amount = state.amount)]` | The complete destination and work list, including order and duplicates. |
| `must commit to Review requests any` | The destination stage. Add `ensuring` to constrain fields of `next`. |
| `must not emit Refunds.Pay` | No payment request on this decision. The rule may still commit or refuse. |
| `per case at most 1 Refunds.Pay` | The total number of payment requests over the life of a claim. |

All applicable contracts must hold. To require an exact answer on every input, add the following declaration.

```fox
contracts complete otherwise reject OutOfOrder
```

The fallback here is an independent requirement. It requires refusal on each ordinary pair that no step contract selects. A new handler that pays before inspection would violate it. Once a contract selects a pair, the fallback cannot fill holes in its `when` conditions. Expiry always needs its own coverage. Only an exact refusal or an exact destination with a complete request list counts towards completeness.

## Can this case happen?

In this shop, a refund at the limit goes to a manager after inspection. Can the desk actually get a claim into review at exactly that amount?

A contract can describe a record that the current rules never create. A `cover` asks the compiler to find a way there from a fresh case. Add `yields` to require a particular outcome on the last input.

```fox
cover AtLimit {
  in Pending on Inspector.Passed when state.amount == state.limit
  yields commit to Review requests exactly []
}
```

An `example` records a sequence you choose. This one catches two different mistakes with approvals.

```fox
example RepeatedApproval {
  Desk.Open(amount = 5000, limit = 5000) -> Pending(amount = 5000, limit = 5000)
  Manager.Approve -> reject OutOfOrder
  Inspector.Passed -> Review(amount = 5000)
  Manager.Approve -> Requested emit Refunds.Pay(amount = 5000)
  Manager.Approve -> reject OutOfOrder
}
```

An example starts fresh unless you supply a record with `in`. Include every expected request in order. Use `given a, b: Account` for two distinct sample identities, also distinct from quoted keys. A supplied starting record lets you test a hypothetical case without claiming that the current rules can reach it.

[Compare the coverage report](../verification/checks/results.md#what-does-partial-coverage-mean) with [the proof of one payment per claim](../semantics/histories.md#one-payment-per-claim).
