---
title: Run a decision from Lean
---

The shop sets a $50 review limit. An inspector passes a $49.99 claim and a $50 claim. Your application needs to request payment for the first and wait for a manager on the second. Generate a library from the [refund rules](../../examples/refund.vow) to try both calls.

## Generate and recover a decision

The compiler generates a Lean library and a companion proof. Keep imported libraries next to the process. Recovery expands the selected declarations under their local names. The recovered file uses integer minor units, zero-based choice labels, inlined policies and expanded collection fields. Comments retain the original scale, label order and policy definitions. Use `--against` to check those declarations against the original source.

```sh
./vow generate --out /tmp/shop examples/refund.vow
./vow verify examples/refund.vow /tmp/shop/App_Shop_Returns.proof.lean
./vow extract --against examples/refund.vow /tmp/shop/App_Shop_Returns.lean > /tmp/Recovered.vow
./vow check /tmp/Recovered.vow
```

Keep `App_Shop_Returns.lean` and `App_Shop_Returns.proof.lean` together. The proof includes the emitted definitions and compares the adjacent file with the saved text on replay. To try the decision, append the following examples to a separate copy of the library.

## Call the refund decision

```lean
open App_Shop_Returns
example : runCase (.S_Pending 4999 5000) .E_Inspector_Passed =
    some (.commit .S_Requested [.W_Refunds_Pay 4999]) := by rfl
example : runCase (.S_Pending 5000 5000) .E_Inspector_Passed =
    some (.commit (.S_Review 5000) []) := by rfl
example : runCase .S_fresh (.E_Desk_Open 0 5000) = none := by rfl
```

`runCase` returns `none` for a field outside its range. A valid input returns either a refusal with its reason or a commitment with the saved record and ordered requests. Constructor arguments follow declaration order, with fixed fields first. The host must preserve the identity of keys and supply each field in the correct position.

## Handle a late answer

The support desk waits five minutes for an AI draft. A reply one millisecond late arrives after the ticket belongs to a person.

```sh
./vow generate --out /tmp/support examples/support.vow
```

For a timed process, generate [Support](../../examples/support.vow) and call `runTimed state ageMs input`. Supply elapsed milliseconds since stage entry. Use `none` for a wake and `some event` for an external message. The host can schedule the first overdue millisecond using `delayMs`.

```lean
open App_Support_Triage
example : runTimed (.S_WaitingForAI 1) 300000 none = some [] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_WaitingForHuman 1) [.W_ReviewQueue_Assign 1],
          .reject "OutOfOrder"] := by rfl
```

Persist the ordered results together. A late refusal leaves the earlier escalation in effect. Keep the entry time on a same-stage update. A new stage starts at the time of the turn. An invalid input or an injected expiry returns `none`.

## Compare recovered rules

For a single process, the [reader](../../Fox/Application/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. The [roundtrip theorem](../../Fox/Application.lean) establishes successful independent recovery of the normalized process whenever generation succeeds. A contract describes intent and can change without altering a handler. Use `--against` to detect such changes, or `verify` for the exact snapshot.

[Compare the source and executable answers](../semantics/code.md), [connect a service](service.md) or [generate a flow](flow-code.md).

## Planned code generation for Scala, Rust and Python

`vow generate` currently produces Lean code. We plan to let applications call the same decisions and [linked flows](flow-code.md) from Scala, Rust and Python. Lean would continue to check temporal assertions such as `always` and `eventually`.

Each target must agree with Lean on saved fields, refusal reasons, deadlines and the order of requests. In the [Shopify cancellation example](recorded-cases.md#replay-a-cancellation), orders C and D both reach `Refunding`. Only D needs to close an investigation before requesting the refund. Generated handlers can share code only if they preserve that difference.

For linked flows, a blocked delivery must leave every participant unchanged and send no requests. Each target needs an independent extractor that recovers the normalized Fox rules and a separate proof that the generated decisions agree with the source.
