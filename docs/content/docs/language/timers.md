---
title: Timeouts, retries and handoffs
sidebar:
  label: Timeouts and retries
  order: 6
---

A customer asks for help. The [support desk](../../../examples/support.fox) saves the ticket number and asks an AI agent for a draft. A confident answer goes to the outbox. If the agent is unsure, the desk assigns a person immediately. A silent agent gets five minutes.

## Who answers after five minutes?

The ticket starts in `WaitingForAI`. Only a human answer can produce a reply once the ticket reaches `WaitingForHuman`.

```fox
in WaitingForAI {
  on Agent.Confident(answer) -> ReplyRequested emit Outbox.Reply(ticket, answer)
  on Agent.Unsure -> WaitingForHuman emit ReviewQueue.Assign(ticket)
  after 5min -> WaitingForHuman emit ReviewQueue.Assign(ticket)
}
```

After the handoff the desk waits for a human reply. An answer from the agent now gets the process’s default refusal, `OutOfOrder`.

```fox
in WaitingForHuman {
  on Human.Answered(answer) -> ReplyRequested emit Outbox.Reply(ticket, answer)
}
```

Give a state at most one timeout. Use a positive whole number followed by `ms`, `s`, `min`, `h` or `d`. A day is always 24 hours, so `after 3d` set on Friday at 18:00 ends on Monday at 18:00. If the clocks change that weekend, it ends at 17:00 or 19:00. Expiry must move to a different stage. A refusal or another commit to the same stage keeps the original entry time. Leaving and returning starts a new wait.

## What if the timer arrives late?

At 300,000 ms a confident reply can still win. At 300,001 ms the host must process the expiry first. It then tries the reply against the new record, even if the scheduled wake-up hasn't arrived.

```fox
example DelayedTimer {
  given ticket: Ticket
  given answer: Answer
  in WaitingForAI(ticket)
  at 301s Agent.Confident(answer)
    -> WaitingForHuman(ticket) emit ReviewQueue.Assign(ticket)
    then reject OutOfOrder
  at 302s wake -> idle
}
```

[Late AI reply](../../playground.md?example=support "at 301s Agent.Confident")

Times in an example are offsets from its start. They can stay the same or increase. An omitted time keeps the previous offset. A wake-up checks the current timer. An early or obsolete wake-up does nothing. The application must persist the entry time and arrange delivery. No rule will wake a silent ticket by itself.

In [Intervention](../../../examples/intervention.fox), a person can answer during the five minutes as well. The first accepted answer closes the ticket. Later answers are refused.

In [Deadline](../../../examples/deadline.fox), the second attempt starts four minutes into a five-minute wait. It gets one minute because both attempts use the same stage. For an absolute deadline across several stages, carry an `instant` and compare it with a supplied clock reading. Let the host supply business hours and holidays.

## Which attempt does the reply belong to?

An uncertain reply and a timeout both end the wait. Neither cancels the external job. In [Retry](../../../examples/retry.fox), the process explicitly asks the agent to stop and checks the attempt number on each reply.

For example, after a failed first draft the desk waits ten seconds and requests a second. A late answer for attempt 1 must leave attempt 2 open. The exchange identifies a draft by both ticket and attempt.

```fox
exchange DraftAttempt {
  send AI.Draft by ticket, attempt
  pending Trying
  receive Agent.Ready | Agent.Failed
  cancel AI.Cancel
}
```

An attempt starts with one send and a fresh combination of key values. A matching reply must close the attempt. A stale reply must be refused. If the exchange declares `cancel`, leaving the pending states without a reply requires that cancellation with the old key. A cancellation request alone tells you nothing about whether the agent stopped.

## Which cancellation did the warehouse confirm?

A customer asks the shop to stop a paid order. The warehouse can refuse the first attempt and the shop can try again. A delayed answer to the first request must leave the second open. If the warehouse stays silent for five minutes, the shop asks a person to investigate.

In [Fulfillment](../../../examples/replay/fulfillment.fox), the warehouse request stays open through `Cancelling` and `Review`. Entering `Review` starts a second exchange with the help desk. Both exchanges use the same order and attempt number. If the warehouse answers during review, the process must send `Desk.Close` for that review. A person who confirms the stop completes the review directly. [Replay the sample orders](../verification/checks/recorded-cases.md#replay-a-cancellation) to see which replies lead to refunds.

## Will the work finish?

Return to the [single-draft support desk](../../playground.md?example=support). A customer wants an answer, but the timer can only end the wait for AI.

```fox
progress StopWaitingForAI {
  from WaitingForAI eventually WaitingForHuman | ReplyRequested assuming timers
}
```

This promise relies on delivery of an armed timer if the ticket stays there. Finishing the ticket also needs a human response. Name a fair input with `assuming Human.Answered`. It must eventually commit if a suitable input stays continuously available. A stream of refused inputs cannot satisfy that promise.

[Countdown](../../../examples/countdown.fox) illustrates why the distinction matters. Pauses can continue indefinitely. Every accepted tick either reduces the remaining budget or finishes the case. [Polling](../../../examples/polling.fox) lets ticks move the case between two stages where the same finishing event stays available.

[Check the two progress claims](../verification/checks/progress.md) or [follow the handoff in the application](../verification/generated-code/service.md).
