---
title: Event handlers and refusals
sidebar:
  label: Handlers and refusals
  order: 4
---

An engineer issues drawing A at revision 2. A supervisor opens that version. Before the supervisor approves it, the engineer issues revision 3. Approval for revision 2 must leave revision 3 waiting. Neither version should reach the machine until the supervisor releases revision 3.

## Decide which rule applies

The [factory](../../../../examples/manufacturing.vow) keeps one order per `OrderId`. While the order is `Awaiting`, the engineer can raise its revision. Only a supervisor who names the current drawing and revision can queue it.

```fox
in Awaiting(drawing, revision) {
  on Engineer.Amend {
    when event.revision > state.revision
      -> Awaiting(drawing, revision = event.revision)
    else -> reject OutOfOrder
  }

  on Supervisor.Release {
    matching drawing, revision else -> reject WrongDrawing
    -> Queued emit Machine.Queue(drawing, revision)
  }
}
```

[Drawing revisions](../../playground.md?example=manufacturing "matching drawing, revision")

| Event while waiting for A, revision 3 | Decision |
| --- | --- |
| Amend to revision 2 | Refuse with `OutOfOrder`. |
| Release A, revision 2 | Refuse with `WrongDrawing`. |
| Release A, revision 3 | Save `Queued` and request `Machine.Queue(A, 3)` once. |

## Read fields and share handlers

Use `state.revision` for the saved value and `event.revision` for the incoming one. A pattern can bind a field by name or rename it with `revision as saved`. A bare name needs a binding or a fixed field. In a destination, `drawing` means `drawing = drawing`. Give each required field once. Argument order is immaterial.

A block such as `in Waiting | Retrying` shares its handlers. Each alternative must supply the same bindings and agree on the types of the fields the handlers read. A timeout can read the saved record and has no event fields.

## Check the input in order

For one prior state and event, apply the following tests in order.

1. `matching` compares the listed saved and incoming fields. Any mismatch gives the written refusal. Both sides need the same field names and types. There is no saved record at opening.
2. `require` checks eligibility. If both tests would fail, the matching refusal wins.
3. Give one direct answer or use `when` clauses. Exactly one answer must apply to each remaining input. Overlapping guards fail even when their answers agree. A local `else` covers the inputs where every guard is false.

A commit can issue several requests. Keep them in the order written, even if a request occurs twice. A refusal keeps the prior record and emits nothing. A successful decision that saves the same record still counts as a commit.

Give every source event an explicit handler somewhere. At least one opening must be able to commit. A state and event pair may have only one handler. End the process with `otherwise reject Reason`. It covers pairs with no handler. A gap inside a handler fails the check.
