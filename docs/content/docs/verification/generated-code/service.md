---
title: Store a ticket and deliver its requests
sidebar:
  label: Connect a service
  order: 2
---

A customer asks for help. The agent answers after the five-minute deadline. The support desk has to queue human review once, even if the same late answer arrives twice. The generated library decides what to save. Your service must keep the updated ticket and its outgoing requests together.

## Connect your own service

[HandoffHost](../../../../examples/HandoffHost.lean) connects the [AI handoff](../../../../examples/handoff.fox) to an in-memory ticket store. Run it from a source checkout after `lake build`.

```sh
lake exe vowfox generate --out target/handoff docs/examples/handoff.fox
lake env lean -o target/handoff/App_Help_Handoff.olean target/handoff/App_Help_Handoff.lean
lake env bash -c 'LEAN_PATH="$PWD/target/handoff:$LEAN_PATH" lean --run docs/examples/HandoffHost.lean'
```

The example opens a ticket, accepts the timeout before a late AI answer and retries the same delivery. Only one human assignment remains in the outbox.

Supply two functions to [`Runtime.Adapter`](../../../../../Fox/Application/Runtime.lean). `load` reads one case or returns the generated `initial` store. `commit` receives the key, expected revision, next store and optional wake time. Save the store, its outbox and the wake time in one conditional transaction. A missing wake cancels the previous timer. Return false on a revision conflict. The caller gets `StaleRevision` and can reload the case.

Call `adapter.submit machine key command` to process a delivery. Your application owns authentication, persistence, the scheduler and the worker that drains the committed outbox. The demo uses a single thread. In a separate Lean project use the same `lean-toolchain` and declare the Vowfox checkout as a Lake dependency so Lean can import `Fox.Application.Runtime`.

## Save a decision and its work together

Start with `initial`. Call `post store id revision now input` with a delivery ID, the current revision, a monotonic time in milliseconds and `.event e`, `.wake` or `.undo`. The [runtime](../../../../../Fox/Application/Runtime.lean) applies a due expiry first. An undo restores the last reversible record. Publication in [Budget](../../../../examples/budget.fox) clears the undo stack.

On success the result contains the answers and the next store. Save the whole store only if the previous revision still matches. Every processed delivery consumes its ID, including an ordinary refusal or an early wake. A retry of that ID returns `Duplicate`. The outbox retains the requests in order, including repeated identical requests. The theorem `Runtime.posts_sound` proves that this order survives any number of turns and that a processed ID stays blocked after later posts. Use the case key and position in that list to identify each request. The host must persist the store, schedule wake-ups and handle delivery retries.

## Record corrections

At a print shop, a press operator can correct the number of copies credited to an earlier receipt. [The journal](../../language/receipts.md#correct-one-entry-in-a-journal) keeps later receipts intact.

[Printing](../../../../examples/printing.fox) uses `postJournal book id revision command`. Begin with an empty `Journal.Book`. An ordinary command carries a record with its fields in declaration order. Adjustments supply the operation, actor, receipt and amount. Authenticate the actor before submission. Only accepted journal entries advance the revision. Save the returned book and any work together.

## Recover after a restart

To replay a process, pass the ordered list of `Runtime.Command` values to `Runtime.replay machine initial`. The result includes the final store and the requests from each turn. Use `Delivery.requests encode batches` to number those requests and [compare the receiver's receipts](../../semantics/delivery.md#delivery-after-a-crash) with the replay. Use the same payload encoding as the sender.

If several requests were in flight, call `Delivery.resume model key encode save update start batches ack sent rows`. The sender supplies the numbers acknowledged and sent. The receiver supplies its ordered receipts. On success, persist the restored inbox and acknowledgement count together, then send the pending requests in order. Use `Delivery.identify model key` to recover each request ID.

`Runtime.nextWake machine store` gives the first millisecond when the timer is overdue. For journals and flows, [`Audit.replayJournal` and `Audit.replayFlow`](../../../../../Fox/Application/Audit.lean) check the commands supplied by the host.

[Follow one delivery through a crash](../../semantics/delivery.md).
