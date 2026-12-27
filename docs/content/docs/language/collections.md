---
title: Queues, optional values and sets
sidebar:
  label: Queues and sets
  order: 3
---

A review desk needs to keep scores in arrival order. The same score can occur twice. A proposal needs two different people to approve it. Saving the same voter twice would change the decision. Use a sequence for the scores and a set for the voters.

## Which item comes next?

The [queue](../../../../examples/queue.vow) holds two scores. An empty queue refuses a pop. Otherwise the process saves the first score and removes it from the queue.

If the desk receives 4 and then 7, one pop selects 4 and leaves 7 in the queue. Before the first pop there is no selected score. Zero is a valid score, so the process uses an optional value to represent that distinction.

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

The [approval process](../../../../examples/approvals.vow) records three eligible people when the proposal opens. It copies that roster on every update. One person can withdraw a vote. Only a different eligible person can supply the second vote.

```fox
    on Review.Vote(who) {
      require contains(state.roster, who) else -> reject Ineligible
      when contains(state.votes, who) -> reject AlreadyVoted
      when size(state.votes) == 0
        -> Voting(roster = state.roster, votes = insert(state.votes, who))
      else -> Approved emit Decisions.Approve
    }
```

[Proposal votes](../../playground.md?example=approvals "when contains(state.votes, who)")

A set holds between zero and its declared capacity, from 1 to 16. Use a key type for its elements. Declare sets on states and pass individual keys in messages. `members(first, second, third)` requires distinct keys. `empty(first)` uses a key of the right type to fill unused storage. It has size zero.

Use `contains` to test membership and `size` to count members. Inserting a present key or removing an absent one leaves membership unchanged. Handle a full set before admitting a new key. The [invoice process](../../../../examples/billing.vow) refuses a third invoice and accepts two equal amounts with different IDs. Removing that capacity check gives a counterexample.

The [expansion](../../../../Fox/Decision/Collections.lean) gives each set a count, numbered key fields and a uniqueness invariant over the occupied slots. For `votes`, reserve `votesCount`, `votesKey1` and `votesKey2`. Local checks reason about symbolic IDs. Recovery and exact record comparisons use the expanded fields in storage order, including padding. To specify just membership, use `ensuring contains(next.votes, event.who)`.
