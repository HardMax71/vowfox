# Write a process

A manager approves a refund before the inspector has seen the item. Should the shop pay, save the approval for later or refuse it?

In the [refund process](../examples/refund.vow), the shop refuses. The claim stays open. If the inspector later sends the claim for review, the manager must approve it again.

## What does one case remember?

The opening event supplies the facts the shop needs to keep.

```fox
start Desk.Open(amount, limit) -> Pending(amount, limit)
```

A claim starts without a saved record. The desk supplies the amount and the shop's limit. The process saves both. Tomorrow's change to the shop limit won't change this claim.

| Declaration | What it tells you |
| --- | --- |
| `module Shop.Returns` | Which process the file defines. |
| `key Claim` | How the application identifies one claim. |
| `source Desk = Open(amount: Cents, limit: Cents)` | Which facts the desk can supply. |
| `sink Refunds = Pay(amount: Cents)` | Which work the shop can request. |
| `process Refund by Claim` | Which key the application uses to find the case. |
| `state Pending(amount: Cents, limit: Cents) \| Review(amount: Cents) \| Requested \| Declined` | Which records the application can save. |

The application supplies the routing key separately. If a reply also carries an order number, check it against the saved number. In [Support](../examples/support.vow), `fixed ticket: Ticket` copies the ticket from every opening event into every saved state. Omit it from state declarations, state patterns and destinations. Include it in concrete expected records and in requests that need it.

Use one UTF-8 file per module, library or flow. Write `//` for a comment through the end of the line. Names are case-sensitive. Use ASCII letters followed by letters or digits. Start module segments, types, states, ports, message names, refusal reasons and property names with a capital letter. Start fields and local bindings with a lower-case letter. The [grammar](../spec/Fox.g4) lists the reserved words.

Keep names unique within each group of types, ports, states and properties. Contracts, invariants, examples, covers, histories, exchanges, progress claims, commitments and compensation names share the property names. Several handlers can refuse for the same reason.

## Choose the facts a rule can use

| Declaration | Allowed values and operations |
| --- | --- |
| `key Account` | Copy an identity or test whether two identities are equal. Examples can use a quoted key such as `"customer-42"`. |
| `type Cents = Int[1..50000]` | Whole amounts from 1 through 50,000 inclusive. Both bounds must be nonnegative and below \(2^{31}\). |
| `type Price = decimal[0.01..999.99]` | Exact prices with two fractional digits. Both bounds need the same scale. The upper bound in minor units must be below \(2^{31}\). |
| `type Tier = Regular | Express` | Choose one label. Labels must be unique across choice types. |
| `type Choice = optional[Score]` | Hold one score or leave it absent. |
| `type Entries = sequence[Score,2]` | Keep at most two scores in order. Duplicates are allowed. |
| `allowed: Bool` | Store a flag. Use `true` or `false` in an example and `when state.allowed` in a rule. |
| `type Voters = set[Person,2]` | Save up to two distinct keys of type `Person` in a state. |
| `instant Time` | Milliseconds since the Unix epoch, from 0 through \(2^{63}-1\). Copy and compare values such as `9000ms`. |

A price and a count can have the same bounds and still be different types. Give them different names. Two processes that need the same type can import it from a [library](../examples/dispatch/types.vow). An alias keeps the original type's identity. Keep the library and the importing modules in the same directory and import the types used in selected message fields.

A Boolean field accepts a predicate such as `allowed = not event.blocked`. Keep Boolean field and binding names distinct from names used for other types in the same process. In a process with flags the compiler reserves `FoxBoolean`. The generated library and recovered rules use that type with 0 for false and 1 for true.

Vowfox uses exact integer arithmetic. Use `+`, `-` and multiplication by a nonnegative integer literal. The result must fit the declared range when you save or emit it. An intermediate result can lie outside that range. Write `0` or digits with no leading zero.

Read expressions in this order, starting with the strongest binding. Parentheses and field access come first, then multiplication, addition and subtraction, one comparison, `not`, `and`, `or` and `implies`. Subtraction groups to the left and implication to the right. Comparisons are `==`, `!=`, `<`, `<=`, `>` and `>=`. Only numbers and instants have an order. Compare an instant literal with a typed field.

To choose a value inside a rule, write `(if state.count == 0 then event.first else event.second)`. Both arms must have compatible value types.

## How does a shop choose a shipping lane?

The [pricing policy](../examples/rates/before.vow) sends express orders and orders worth at least 100.00 to the priority lane.

```fox
policy route(tier: Tier, price: Price) -> Lane {
  when tier == Express or price >= 100.00 -> Priority
  else -> Standard
}
```

Call it with `route(tier, price)`. A policy reads its parameters and can call an earlier policy. The first true condition wins. Supply an `else` result or use `match` with exactly one arm for every label. The [membership example](../examples/membership.vow) uses `match` in both a policy and a handler. In a contract covering several routes, narrow the premise with `state is Account and event is Desk.Leave`.

Use `100.00` for a two-place price. Fox rejects `100` and `100.0` in that position. Use separate types for different currencies. Two amounts with the same scale can still have different types. Currency conversion and rounding need an explicit business rule outside this arithmetic.

## Which item comes next?

The [queue](../examples/queue.vow) holds two scores. An empty queue refuses a pop. Otherwise the process saves the first score and removes it from the queue.

```fox
    on Input.Pop {
      when size(state.queue) > 0 ->
        Ready(queue = tail(state.queue), selected = some(atOr(state.queue, 0, 0)))
      else -> reject Empty
    }
```

Use `items(4, 7)` or `empty(0)` to start a sequence. Guard `append(state.queue, n)` against a full queue and `tail(state.queue)` against an empty one. The range check catches a missing guard. `atOr(state.queue, 0, 0)` reads slot zero and falls back to zero if the queue is empty. The index must be a literal below the declared capacity.

An optional field accepts `some(n)` or `none(0)`. Test it with `present(state.selected)` or read `valueOr(state.selected, 0)`. The argument of `none` or `empty` fills unused storage. It must fit the element type.

Use an integer, decimal, choice, instant or key element type. Sequences have a capacity from 1 to 16. Optional values and sequences can appear in messages and states. Use qualified names such as `event.queue`, `state.queue` and `next.queue` and give each field name the same type everywhere. Reserve the generated names `queueCount`, `queueItem1` and `queueItem2`. Exact record checks include unused slots. Use `ensuring` with the accessors to check only occupied slots.

## Can one reviewer vote twice?

The [approval process](../examples/approvals.vow) records three eligible people when the proposal opens. It copies that roster on every update. One person can withdraw a vote. Only a different eligible person can supply the second vote.

```fox
    on Review.Vote(who) {
      require contains(state.roster, who) else -> reject Ineligible
      when contains(state.votes, who) -> reject AlreadyVoted
      when size(state.votes) == 0
        -> Voting(roster = state.roster, votes = insert(state.votes, who))
      else -> Approved emit Decisions.Approve
    }
```

A set holds between zero and its declared capacity, from 1 to 16. Use a key type for its elements. Declare sets on states and pass individual keys in messages. `members(first, second, third)` requires distinct keys. `empty(first)` uses a key of the right type to fill unused storage. It has size zero.

Use `contains` to test membership and `size` to count members. Inserting a present key or removing an absent one leaves membership unchanged. Handle a full set before admitting a new key. The [invoice process](../examples/billing.vow) refuses a third invoice and accepts two equal amounts with different IDs. Removing that capacity check gives a counterexample.

The [expansion](../Fox/Decision/Collections.lean) gives each set a count, numbered key fields and a uniqueness invariant over the occupied slots. For `votes`, reserve `votesCount`, `votesKey1` and `votesKey2`. Local checks reason about symbolic IDs. Recovery and exact record comparisons use the expanded fields in storage order, including padding. To specify just membership, use `ensuring contains(next.votes, event.who)`.

## Decide which rule applies

The [drawing process](../examples/manufacturing.vow) lets an engineer amend a drawing. A supervisor must release the revision the factory actually holds.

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

Use `state.revision` for the saved value and `event.revision` for the incoming one. A pattern can bind a field by name or rename it with `revision as saved`. A bare name needs a binding or a fixed field. In a destination, `drawing` means `drawing = drawing`. Give each required field once. Argument order is immaterial.

A block such as `in Waiting | Retrying` shares its handlers. Each alternative must supply the same bindings and agree on the types of the fields the handlers read. A timeout can read the saved record and has no event fields.

For one prior state and event, apply the following tests in order.

1. `matching` compares the listed saved and incoming fields. Any mismatch gives the written refusal. Both sides need the same field names and types. There is no saved record at opening.
2. `require` checks eligibility. If both tests would fail, the matching refusal wins.
3. Give one direct answer or use `when` clauses. Exactly one answer must apply to each remaining input. Overlapping guards fail even when their answers agree. A local `else` covers the inputs where every guard is false.

A commit can issue several requests. Keep them in the order written, even if a request occurs twice. A refusal keeps the prior record and emits nothing. A successful decision that saves the same record still counts as a commit.

Give every source event an explicit handler somewhere. At least one opening must be able to commit. A state and event pair may have only one handler. End the process with `otherwise reject Reason`. It covers pairs with no handler. A gap inside a handler fails the check.

## Say what must happen

In [Budget](../examples/budget.vow), a reservation must increase the amount used and keep the original limit.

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

Use `in fresh` for an opening, `in A | B` for a group of saved states, or `in any` to include both saved and fresh cases. `on any` covers ordinary inputs. Name a timeout separately with `in WaitingForAI after 5min`. A field used in a premise must exist with the same type on every selected variant.

| Requirement | What it protects |
| --- | --- |
| `must reject Closed` | The exact reason, unchanged record and absence of work. |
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

## Who answers after five minutes?

In [Support](../examples/support.vow), an uncertain agent sends the ticket to a person immediately. Silence gives the person the same job after five minutes.

```fox
in WaitingForAI {
  on Agent.Confident(answer) -> ReplyRequested emit Outbox.Reply(ticket, answer)
  on Agent.Unsure -> WaitingForHuman emit ReviewQueue.Assign(ticket)
  after 5min -> WaitingForHuman emit ReviewQueue.Assign(ticket)
}
```

Give a state at most one timeout. Use a positive whole number followed by `ms`, `s`, `min` or `h`. Expiry must move to a different stage. A refusal or another commit to the same stage keeps the original entry time. Leaving and returning starts a new wait.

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

Times in an example are offsets from its start. They can stay the same or increase. An omitted time keeps the previous offset. A wake-up checks the current timer. An early or obsolete wake-up does nothing. The application must persist the entry time and arrange delivery. No rule will wake a silent ticket by itself.

In [Intervention](../examples/intervention.vow), a person can answer during the five minutes as well. The first accepted answer closes the ticket. Later answers are refused.

In [Deadline](../examples/deadline.vow), the second attempt starts four minutes into a five-minute wait. It gets one minute because both attempts use the same stage. For an absolute deadline across several stages, carry an `instant` and compare it with a supplied clock reading. Let the host supply business hours and holidays.

An uncertain reply and a timeout both end the wait. Neither cancels the external job. In [Retry](../examples/retry.vow), the process explicitly asks the agent to stop and checks the attempt number on each reply.

```fox
exchange DraftAttempt {
  send AI.Draft by ticket, attempt
  pending Trying
  receive Agent.Ready | Agent.Failed
  cancel AI.Cancel
}
```

An attempt starts with one send and a fresh combination of key values. A matching reply must close the attempt. A stale reply must be refused. If the exchange declares `cancel`, leaving the pending states without a reply requires that cancellation with the old key. A cancellation request alone tells you nothing about whether the agent stopped.

In [Fulfillment](../examples/replay/fulfillment.vow), the warehouse request stays open through `Cancelling` and `Review`. Entering `Review` starts a second exchange with the help desk. Both exchanges use the same order and attempt number. If the warehouse answers during review, the process must send `Desk.Close` for that review. A person who confirms the stop completes the review directly.

## Will the work finish?

```fox
progress StopWaitingForAI {
  from WaitingForAI eventually WaitingForHuman | ReplyRequested assuming timers
}
```

This promise relies on delivery of an armed timer if the ticket stays there. Finishing the ticket also needs a human response. Name a fair input with `assuming Human.Answered`. It must eventually commit if a suitable input stays continuously available. A stream of refused inputs cannot satisfy that promise.

[Countdown](../examples/countdown.vow) illustrates why the distinction matters. Pauses can continue indefinitely. Every accepted tick either reduces the remaining budget or finishes the case. [Polling](../examples/polling.vow) lets ticks move the case between two stages where the same finishing event stays available.

## Has the bank paid?

A payment request records what the application should send. An acknowledgement tells you that the request reached its destination. In [Credit](../examples/credit.vow), only a matching receipt from the bank clears the debt.

```fox
commitment Reimburse {
  issue on Desk.Approve
  keep account, amount
  pending Due
  settle on Bank.Paid into Paid
}
```

The approved account and amount must survive while payment is due. A receipt for 1,200 cents cannot settle a debt of 2,400. The application must authenticate the bank.

[Delivery](../examples/delivery.vow) uses the time on the receipt to decide whether an order arrived on time. A timely delivery can be reported after escalation. An inclusive deadline allows equality. If the courier stops the delivery, the process owes a refund until the ledger confirms it. That new obligation is compensation.

## Undo a decision or correct a receipt?

In [Budget](../examples/budget.vow) a reservation changes a draft. The owner can undo it until publication.

```fox
undo {
  reversible in Draft on Owner.Reserve
}
```

A reversible commit saves the previous record and must emit no work. It must preserve outstanding duties and timer activation. Undo restores the latest saved record. A refusal leaves the stack alone. An irreversible commit clears it. An empty stack gives `NothingToUndo`.

In [Printing](../examples/printing.vow), the press reports four copies and later three more. The first count should have been two. Correcting it must keep the second count. For a run of twelve that leaves seven copies.

A `journal` names the commitment, the entry key and who can amend a total, correct a receipt or reverse a receipt. A `history` supplies command IDs and expected revisions. Only accepted posts consume an ID and increment the revision. Reusing an accepted ID gives `Duplicate` for the same command or `ConflictingId` for a different one. While work is pending, the remaining quantity plus current receipt credits must equal the total.

Use one journal per process. Undo cannot be combined with a journal or an exchange.

## Can two orders use one bench?

The [dispatch flow](../examples/dispatch/flow.vow) connects a sale to a packing job. Its participants share a parcel type.

```fox
flow Dispatch {
  use Shipping.Sale as Sale finish Confirmed
  use Shipping.Pack as Pack finish Ready

  link Sale.Packing.Prepare -> Pack.Warehouse.Prepare
  capacity Bench 1 when Pack.Waiting

  accept Sale.Store.Purchase
  accept Pack.Warehouse.Packed

  check possible(Pack.Waiting)
  check always(Pack.Ready implies Sale.Confirmed)
  check eventually(finished)
  check 2 cases always(not (Pack.Waiting[1] and Pack.Waiting[2]))
}
```

One purchase can put an order on the bench. Can a second purchase do the same before the first parcel leaves? Change the capacity to two and run `./vow check examples/dispatch/flow.vow`. The last assertion fails. Read the two purchases in the report.

Each alias has its own record. A link delivers matching fields to the next participant in the same case. Internal requests run in order before the batch completes. Unlinked requests leave the flow as work. `accept` admits every supported typed payload. An `offer` fixes a specific payload.

Use `avoid` to forbid a combination of stages within one case. A `capacity` counts all matching participants across all cases at the end of a batch. If an ordinary request would exceed the limit, the host refuses the whole batch. If a timer would exceed it, verification fails. The timer has to run.

An assertion starts with one fresh case unless you specify a population. `possible` needs a path to the condition. `always` requires it throughout every path. Read [how flow assertions are checked](verification.md#what-does-a-flow-check-cover) before interpreting `eventually`.

### Which tickets share an agent?

In [Shared](../examples/shared.vow), each case has two participants, A and B. Both use the same retry rules. A single limit covers both participants in every case.

```fox
  capacity Agent 1 when A.Trying | B.Trying

  offer A.Customer.Ask(ticket = "a")
  offer B.Customer.Ask(ticket = "b")

  check 2 cases always(not (A.Trying[1] and B.Trying[2]))
  check 2 cases possible(A.Queued[1] and B.Trying[2])
```

In `B.Trying[2]`, B names the participant and `[2]` selects the second case. Indices start at one. Both offers are available in either case. The first check asks whether the two named participants can ever hold the agent together. The second asks whether B can hold it while A waits for a person.

The flow offers no answers or failure reports from the agent. Only a timeout can move A into the human queue here. See [what changes when the agent reports a failure](verification.md#what-if-many-cases-share-an-agent).

### Can someone change a decision?

Declare the edits that a person can make during the flow. In [Reservations](../examples/reservations.vow) a planner can undo a reservation until publication. The budget can always be published. Someone who keeps reserving and undoing can leave the plan in draft forever.

```fox
  accept Plan.Owner.Publish
  accept Plan.undo

  check always(possible(finished))
  check EG(not finished)
```

In [Recount](../examples/recount.vow) a print job starts with four copies. The press reports two left, then tries to finish with three left. Only a correction can make those numbers agree.

```fox
  offer Run.correct(1)
  accept Run.reverse
```

The correction replaces the amount on one live receipt with one copy. Try removing that line and run `./vow check examples/recount.vow`. The job can no longer finish. Reversing the original count leaves four copies outstanding.

Use `accept Run.amend` for any new total in the declared range, or `offer Run.amend(5)` for a particular total. Similarly, `accept Run.correct` tries every replacement amount for each live receipt. A journal names the actor allowed to make each edit. The flow considers only the edits you expose.

## What can I use in this alpha?

The [grammar](../spec/Fox.g4) describes the syntax. Collections cannot be nested, fixed or passed as policy parameters. Public message shapes must stay stable during a [state or field rename](verification.md#rename-a-live-state).

The [compiler guide](verification.md#generate-and-recover-a-decision) lists the restrictions on code generation.
