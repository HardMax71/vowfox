# Getting started

Vowfox is a language and compiler for business processes. Write your rules and the outcomes you expect in a `.vow` file. If they disagree, the compiler can show you a case where someone would get the wrong answer.

## Does a $50 refund need approval?

A shop allows automatic refunds below $50 after inspection. What happens when the refund is exactly $50?

| Refund | After a successful inspection |
| --- | --- |
| $49.99 | Request payment. |
| $50.00 | Ask a manager to review it. |
| $50.01 | Ask a manager to review it. |

In the [refund process](../../examples/refund.vow), amounts are in cents. The shop records the limit when it opens the claim. This rule decides what happens after inspection.

```fox
on Inspector.Passed {
  when amount < limit -> Requested emit Refunds.Pay(amount)
  else -> Review(amount)
}
```

The shop states its requirement separately. At or above the limit, the claim must go to review with the original amount. The shop must request no work yet.

```fox
contract RequireReview {
  in Pending on Inspector.Passed
  when state.amount >= state.limit
  must commit Review(amount = state.amount) requests exactly []
}
```

Change `<` to `<=` in the rule and leave the contract alone. The check fails. Even a one-cent refund with a one-cent limit exposes the mistake. **Checking a rule sends no money.**

## Try it

[Open the refund example](playground.md) or download the [latest release](https://github.com/HardMax71/vowfox/releases/latest). The Linux x86-64 archive includes Z3 and the examples. From the extracted directory, run `./vow check examples/refund.vow`.

For a standalone command, download the `vow-linux-x86_64` artifact from a [Vowfox build](https://github.com/HardMax71/vowfox/actions/workflows/ci.yml). Extract the ZIP and run the following commands in that directory.

```sh
sha256sum --check vow-linux-x86_64.sha256
mv vow-linux-x86_64 vow
chmod +x vow
./vow --version
```

You can move `vow` anywhere. It includes Lean and Z3. On first use it unpacks about 2.2 GB into your local data directory. Later runs reuse those files.

If you have the original alpha archive with `bin/fox`, proofs and code generation need [Elan](https://lean-lang.org/install/). Run `elan toolchain install "$(cat lean-toolchain)"` in that archive.

## Build from source

Install [Lean with Elan](https://lean-lang.org/install/) and [Z3](https://github.com/Z3Prover/z3/releases). Put the `z3` executable on your PATH. From the repository root, run the following commands. Elan reads the [pinned Lean version](https://github.com/HardMax71/vowfox/blob/main/lean-toolchain).

```sh
lake build
lake exe vow check --out /tmp/refund examples/refund.vow
```

Open `/tmp/refund/Shop_Returns.review.md` to see what the shop decided, which work it requested and which contract covers each case. Try the change above, run the check again and restore the rule.

Z3 looks for inputs that exercise or break a rule. To get a proof that Lean can check independently, use `prove`. The second command rechecks the saved proof without running Z3.

```sh
lake exe vow prove --out /tmp/refund examples/refund.vow
lake env lean /tmp/refund/Shop_Returns.lean
```

## What else can I check?

| Question | Example |
| --- | --- |
| Who answers if an AI agent is unsure or takes more than five minutes? | [Support ticket](../../examples/support.vow) |
| May a person take over while the agent is still working? | [Human intervention](../../examples/intervention.vow) |
| Can one person approve twice? | [Two reviewers](../../examples/approvals.vow) |
| Are two invoices for the same amount duplicates? | [Invoice IDs](../../examples/billing.vow) |
| Do recorded decisions follow the rules? | [Replay recorded work](../../docs/verification.md#replay-recorded-work) |
| How long does a retry have if four minutes have already passed? | [One deadline for two attempts](../../examples/deadline.vow) |
| Could a reply to the first attempt settle the third? | [Retries and cancellation](../../examples/retry.vow) |
| Does a partial receipt clear the whole debt? | [Bank transfer](../../examples/credit.vow) |
| Can I undo a reservation after publishing the budget? | [Budget](../../examples/budget.vow) |
| What if the printer corrects an earlier count? | [Print order](../../examples/printing.vow) |
| Can two orders occupy the same packing bench? | [Dispatch](../../examples/dispatch/flow.vow) |

[Write a process](../../docs/language.md) or [read a check result](../../docs/verification.md). The [command guide](../../docs/verification.md#generate-and-recover-a-decision) also shows how to generate a Lean decision library and recover its rules.

This alpha generates code for self-contained processes with or without timers. Undo and journals are outside the code generator. You can check and prove processes that use those features. Your application stores each decision, schedules wake-ups and delivers requests.

To work on the compiler, run `lake test`. The suite checks the examples, changes rules to reproduce mistakes and asks Lean to reject altered proofs.
