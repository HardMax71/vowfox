---
title: What to keep outside a Fox file
sidebar:
  label: What doesn't fit
---

A customer wants a refund because the lamp arrived scratched. Is the scratch bad enough? Somebody has to look at the lamp and decide. What happens after that is a rule: who approves the refund, how long they have and how much the shop may pay. Vowfox covers the second part.

## Who does the rest?

| The process needs | Who supplies it | What the Fox file does |
| --- | --- | --- |
| An answer to "is this complaint justified?" | A person or an AI | Takes the answer as an event. In [AI handoff](../../examples/handoff.fox) a person gets the ticket when no answer comes for five minutes. |
| A currency conversion | Your service | Takes the converted amount as it is. A rule can't multiply by a rate that arrives with the event. |
| Business days, holidays or the end of the month | Your service | Compares the deadline you send with the clock reading you send. See [timers](language/timers.md#what-if-the-timer-arrives-late). |
| Storage, payments and wake-ups | Your service | Gives the next state and the requests to send. The [service guide](verification/generated-code/service.md) shows the rest. |

## Can one order have many parcels?

Not when the number of parcels changes from order to order. A flow has a fixed list of participants in each case. It can [use another flow](language/flows.md#can-a-flow-use-another-flow) twice under two names, but it can't start one per parcel. Check the parcel as its own case and let your service count the finished ones.

## What about cases that are already open?

[Review every affected case](verification/checks/commands.md#review-a-complete-live-population) before changing editions. A change that preserves all new cases can break an old one. A [layout map](verification/generated-code/migrate.md) can rename fields or express a reversible conversion. If any row fails, is missing or remains unresolved, keep the old edition active for everyone.

## How long can a process get?

`check` stays quick, but the proof gets slow. We tried v0.1.0 on a made-up approval chain where each stage can pass, fail, be withdrawn or time out. With 8 stages, `check` took 2 seconds and `generate` took 3 minutes. With 16 stages it was 3 seconds and 23 minutes. The machine had 16 cores and other work to do, so take the times as rough.

Use `check` while you edit. Run `prove` when the rule is ready.

## What belongs in the application?

| Outside Vowfox | Why | What the application does |
| --- | --- | --- |
| Database management and transaction isolation | A checked response has no authority over concurrent writers. | Authorise the caller, read the right revision, save the new state and work together, and reject stale writes. Use the same protection for the whole population during a cutover. |
| Scheduling and delivery | A decision can calculate when a wake becomes due. Only the host knows whether a call happened or an external provider accepted the work. | Keep an accurate clock origin, arrange durable wake-ups, handle retries and reconcile uncertain effects. |
| Automatic extraction of business intent | A branch in an existing service could be an obligation, a workaround or a mistake. Behaviour alone cannot tell them apart. | Start with one owner-approved decision. Supply explicit inputs and expected answers, then compare the old service on the same examples. `extract` only handles Vowfox's own Lean artefacts. |
| Language-specific SDKs | Packaging a host client for each language would duplicate wire conversions, error handling and lifecycle choices. | Start the [same executable](verification/checks/commands.md#run-a-checked-process) from any language. Check the version and replay the [protocol transcripts](../../../runtime/protocol/README.md) through the integration. |

For a new service, make the returned decision the source of the state change and ordered work. For an existing service, compare replies without performing any work first. Once the owner accepts the differences, switch the decision path and remove the old branch. A direct write or a hidden second decision can bypass this boundary.

## How does a service use the rule?

[Pack the approved source](verification/checks/commands.md#run-a-checked-process) and call the same evaluator from every service. The service supplies the saved facts and an event. Vowfox returns the decision and the work it requires. Keep the decision in the Fox file. For a service written in Lean you can also [generate a library with a proof](semantics/code.md#compare-the-executable-answer).

If you already have a working service, [replay a log](verification/checks/replay.md) of its decisions to see where they differ from the rule.
