---
title: Deadlines and progress
sidebar:
  order: 6
---

The [support desk](../../../../../examples/support.vow) asks AI for a draft. If the agent is unsure or its five minutes run out, a person takes over. The desk can schedule a handoff, but it needs someone to answer the ticket before it can request a reply.

## Will a customer get an answer?

```sh
./vow prove --out /tmp/support examples/support.vow
./vow prove --out /tmp/support examples/countdown.vow
```

In [Support](../../../../../examples/support.vow) the first promise is to stop waiting for the agent. It depends on timer delivery. The second is to request a reply. It also depends on a person answering the ticket. Neither promise establishes that the customer received the message.

A fair event must eventually commit if it stays continuously available. The checker looks for an eligible payload using saved fields and values at the ends of the declared ranges. In [Countdown](../../../../../examples/countdown.vow) a tick carrying 3 is refused, while 5 works. The proof must cover every accepted value. It also checks that the assumptions allow a continuation.

## Check that a loop makes progress

The [countdown](../../../../../examples/countdown.vow) isolates one part of a retry policy. A pause keeps the budget. A tick with a signal above 3 spends one unit, or finishes the case if the budget is already zero. A stream of pauses alone would keep the case open. The progress claim assumes that eligible ticks keep coming.

A countdown can start at 100,000. Vowfox can prove progress without trying every starting value. It checks that pauses never increase the budget and every accepted tick either finishes the case or reduces the budget. A nonnegative budget cannot decrease forever.

For cycles the checker looks for a common fair event throughout a group of stages or a fair timer in one stage. A timer can interrupt the availability of an ordinary event. Where necessary the checker tries the sum of integer fields as a decreasing quantity. To bound requests it computes an allowance for each stage and checks how every decision spends it.

Undo can increase a counter. The proof for edited histories therefore uses a separate argument. It allows valid adjustments within a stage and restoration across reversible decisions. Neither operation retracts work already requested. This covers more changes than a real stack or journal permits. The checker can return inconclusive when it needs a tighter description. Covers and progress sources still need a witness without edits.

## Find one sequence of events

A cover needs one witness. If a counter starts at zero and the only way to close a case is to count up to 85, the checker can follow all 85 increments. It evaluates each known sum as it goes. At a given depth the checker can keep one copy of each identical symbolic record and condition.

Suppose the opening amount is zero or one and each step doubles it. After thirteen steps the amount is $$8192x$$, where $$x$$ is the opening amount. The checker stores the multiplier once. A step that can only leave the record unchanged still counts as a witness to that decision. Repeating it opens no new choices, so the search can stop following the zero branch.

For a conditional update such as `n + (if n == 0 then 1 else n)`, copying the previous expression into each occurrence of `n` can triple its size at every step. The witness search gives large saved values a name and adds an equation defining each one. [Lean checks](../../../../../Fox/History/Model.lean) that a satisfying assignment reconstructs the same record.

## How many retries can I check?

In the [cancellation example](recorded-cases.md#replay-a-cancellation), a warehouse refusal can arrive before the timeout or during review. Either way, the next cancellation gets a higher attempt number. The checker uses that fact to [prove that the shop never reuses a number](../../semantics/histories.md#numbered-attempts) and stays within the request limit. The attempt field can have a different name between requests.

With the retry rules and contracts extended to eight attempts, direct search used to run out of paths. With the same two covers for the second attempt, `check --strict --verbose` now visits 21 history prefixes at two, eight and 64 attempts. The separate reachability check still has to reach the last refusal to exercise the branch that stops retries. It can reuse a previous visit when the record and the constraints on its values agree.

If the numbers decrease or the checker cannot establish the bound, it can compare the actual keys along each history. Undo and journal adjustments need the separate argument above. Direct search allows 2,000 prefixes and candidates. A path condition or saved field can grow to 4,096 expression nodes, including equations for saved values. The reachability check has its own budget of 2,000 probes. Exhausting a budget leaves the corresponding question inconclusive.
