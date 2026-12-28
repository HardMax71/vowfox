---
title: Coverage and diagnostics
sidebar:
  order: 3
---

A shop takes a return, inspects the item and asks a manager to approve larger refunds. A manager can send approval too early or send it twice. How do you know which of those decisions the [refund file](../../../../examples/refund.fox) specifies?

## Read the result

<span id="what-the-compiler-checks"></span>

With the original refund file, `./vowfox check examples/refund.fox` prints one line.

```text
ok  examples/refund.fox  (25/25 routes fully covered, 1 example passed)
```

A route pairs a stage with an event. Here, five stages including a fresh claim and five events give 25 routes. Each has a contract that specifies the full decision. The example checks one sequence of events.

The refund file checks several claims about the same payment.

| Question | Where to look |
| --- | --- |
| Who reviews a refund at the limit? | [RequireReview](../../../../examples/refund.fox) covers every amount at or above the saved limit. |
| Can a claim ever reach that situation? | The `AtLimit` cover asks for a sequence starting with a fresh claim. |
| What if a manager approves twice? | The `RepeatedApproval` example replays those particular events. |
| Could any sequence request payment twice? | The `OnePayment` contract counts payment requests across the whole case. |
| Has the bank paid? | The refund file stops at the payment request. [Credit](../../../../examples/credit.fox) also records a matching bank receipt. |

## When a rule breaks a contract

The [refund file](../../../../examples/refund.fox) normally sends a claim at the limit to a manager. The **Auto** version below requests payment instead. The contract still requires review.

[Refund at the limit](../../../playground.md?bug=refunds "when amount < limit")

One possible result is a one-cent claim with a one-cent limit.

```text
error[contract]: rule violates `RequireReview`
  --> examples/refund.fox:16:7
   |
16 |       when amount <= limit -> Requested emit Refunds.Pay(amount)
   |       ^^^^^^^^^^^^^^^^^^^^
   = input: Pending(amount = 1, limit = 1) + Inspector.Passed
   = expected: Review(amount = 1), no requests
   =    found: Requested, request Refunds.Pay(amount = 1)
   = contract: examples/refund.fox:35
   = help: check which branch should handle equality. `<=` includes it.
   = note: this check starts from any record with valid field values
```

Start at line 16, column 7. The underlined condition includes the exact limit, so the shop would request payment. The contract on line 35 requires review. If the contract matches the shop's policy, change `<=` back to `<`.

A process check considers every record that fits the types. A shop may still have claims open under earlier rules. A reported record might be impossible to create from a fresh claim today. Use a cover to look for a way to reach it.

## When two rules match the same input

Someone adds a line to the refund rules, so claims from $50 go to a manager. The old line still pays every claim below the saved limit.

```fox
when amount < limit -> Requested emit Refunds.Pay(amount)
when amount >= 5000 -> Review(amount)
```

A $50 claim with a limit of $50.01 matches both.

```text
error[guard]: more than one rule matches this input
  --> examples/refund.fox:16:7
   |
16 |       when amount < limit -> Requested emit Refunds.Pay(amount)
   |       ^^^^^^^^^^^^^^^^^^^
   = input: Pending(amount = 5000, limit = 5001) + Inspector.Passed
   = line 16: Requested, request Refunds.Pay(amount = 5000)
   = line 17: Review(amount = 5000), no requests
   = help: make the conditions mutually exclusive
   = note: this check starts from any record with valid field values
```

Decide which line should win and narrow the other one. You get this error even when both lines give the same answer.

## What does partial coverage mean?

<span id="why-a-passing-check-can-have-warnings"></span>

The [bank transfer](../../../../examples/credit.fox) starts when the desk approves a payment to a particular account. The debt stays open until the bank confirms the full amount for that account. The file leaves some decisions unspecified, including what to do if the receipt arrives before approval.

All written claims pass. Five routes still leave some inputs or decisions open. The local command `./vowfox check --out /tmp/shop examples/credit.fox` also saves a review file.

[Bank transfer](../../../playground.md?example=credit "matching account, amount")

```text
partial  examples/credit.fox  (1/6 routes fully covered, 1 example passed)
warning: contracts leave some decisions open on 4 routes
warning: some inputs have no contract on 1 route
```

Open `/tmp/shop/Billing_Credits.review.md` and look at the protection column. For example, what should happen if the bank reports a payment before the desk approves a transfer? The rule refuses it with `OutOfOrder`. No step contract requires that refusal.

Each row lists the prior record, input, condition, decision, requests in order, applicable contracts and source lines. The compiler splits a row when different contracts apply to different inputs.

| Protection | What to review |
| --- | --- |
| Exact | The required reason or the complete record and request list. Check the requirement with the policy owner. |
| Partial | An applicable contract leaves some part of the answer open. Could a different amount or an extra request still pass? |
| Missing | No step contract applies. Is a refusal intentional? |

One pair of state and event can have both partial and missing inputs. The report gives examples of each gap. `contracts complete` makes gaps fail the check. The proof covers the obligations the process declares. Optional coverage probes in the report can expose gaps even when the file passes.

## When should CI fail?

Use `./vowfox check --strict FILE.fox` in CI. It rejects missing or partial step coverage, unreachable branches and unresolved reachability warnings. For flows, it also requires an assertion and checks the participants. Ordinary `check` lets you work on an incomplete file and reports `partial` with warnings.

`prove`, `generate` and `verify` apply the same checks as `check --strict` by default, including every participant of a flow. To work with a draft, add `--allow-partial` to each command. For example, the following commands report `partial proof` and show that only one of six routes has a complete contract.

```sh
./vowfox generate --allow-partial --out /tmp/credit examples/credit.fox
./vowfox verify --allow-partial examples/credit.fox /tmp/credit/App_Billing_Credits.proof.lean
```

A broken requirement still fails. Use `contracts complete` to make coverage a written requirement. Lean checks the individual coverage and reachability questions used for diagnostics too. The compiler decides which diagnostic questions to ask. To require a particular reachable outcome in the proof, write a `cover`.

In [Billing](../../../../examples/billing.fox), a fixed payment of 100 would pass the examples. The two example invoices both cost 100. The first and subsequent invoice contracts require the actual amount for every accepted bill, so a bill for 1 exposes the mistake.

## Can the process reach this rule?

A route can have an exact contract even when nothing leads into its stage. The [reachability check](../../../../../Fox/Check/Reachability.lean) starts at `fresh` and follows enabled commits. It warns about unreachable states, explicit branches and named step contracts. With `--verbose` you can also see reachable stages without outgoing commits. A completed order often belongs on that list.

The search stops after 2,000 probes or when a [symbolic expression grows too large](progress.md#find-one-sequence-of-events). Disconnected stages can still be ruled out. When the search runs out of room or may need journal adjustments, unresolved cases get an inconclusive warning. These diagnostics leave the exit status of ordinary `check` unchanged. Add a [cover](../../language/contracts.md#can-this-case-happen) and run `prove` to require a witness in the certificate.

## Read JSON output

Add `--json` to get one object per input on standard output, including failed checks. Each object has `command`, `file`, `status`, `exitCode` and `diagnostics`. A process check adds coverage counts, gaps, warnings, assumptions and timer durations. A failed strict coverage check puts that information under the diagnostic's `report`. Flow checks include the populations, explored graphs and participants. When a flow [uses another flow](../../language/flows.md#can-a-flow-use-another-flow), `innerFlows` lists each alias with its open inputs, and `notCarriedOver` lists the inner checks that weren't repeated.

For the broken limit rule, a contract diagnostic identifies the rule and contract lines, the input, the expected answer and the actual answer. Positions start at 1. Numeric counterexamples use the model's storage units, including scaled integers for decimals and numeric identifiers for keys. For a flow assertion, inspect `cases` and `trace`.

For a native target, `status` is `generated` or `verified` on complete coverage. `artifacts` lists the generated native files, each core first. `leanCertified` refers to the Lean companion, `nativeCheck` is `regeneration` and `certified` is false. See [the scope of recovery](../../semantics/code.md#what-a-frozen-file-can-tell-you).

A successful draft check can still say `partial`. For a fully covered Lean proof require both `status` equal to `proved` and `certified` equal to `true`. For [policy comparisons](commands.md#compare-two-policies), distinguish `changed` from `failed`. Both exit with 1.

## Exit status

| Exit status | Meaning |
| --- | --- |
| 0 | The selected command succeeded. |
| 1 | The compiler rejected the input, found a failed obligation or detected a policy change. |
| 2 | The command or its arguments were invalid. |
| 3 | The question remains open. Check for unsupported features, exhausted search, solver failure or an unsuccessful proof. |

For multiple files the command returns the highest status. A failed search for a proof can leave a claim open even when the rules are correct.
