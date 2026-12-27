---
title: Tickets, timers and a shared agent
sidebar:
  label: Tickets and shared agents
  order: 2
---

A support team wants to know which tickets can be waiting at the same time. In `Reviews`, three customers can each start a five-minute wait. In `Shared`, one agent can work on only one draft across all tickets. Both flows let customers ask questions and let timers expire. Neither offers a human answer, so a ticket can remain in the queue.

## How do several timers interact?

Three customers ask for help. Can the first ticket go to a person while the other two still wait for AI? Run the [three reviews](../../../../examples/reviews.fox) with [Support.Triage](../../../../examples/support.fox) in the same directory.

```sh
./vowfox check --verbose examples/reviews.fox
./vowfox prove --out /tmp/reviews examples/reviews.fox
./vowfox verify examples/reviews.fox /tmp/reviews/Reviews-Flow.lean
```

The answer is yes. Start A, wait one second, then start B and C. At 300,001 ms after A started, A is overdue. B and C have each waited 299,001 ms. The example admits only incoming questions, so it makes no claim that anyone will answer.

The second assertion asks whether A in case 1 can wait for a person while B in case 2 waits for AI. The cases share no capacity, so Vowfox builds one table of 71 control states and reuses it for both cases. Listing every pair would take 5,041 rows. Try changing both the case count and B's index to 1000000. Only two cases appear in the assertion, so the same 71 rows suffice.

A single five-minute timer needs two samples, now and the first millisecond after the deadline. In [Parallel](../../../../examples/parallel.fox), two AI reviews can start independently. Suppose the first timer will expire in $$d$$ milliseconds and a new one would run for $$p$$ milliseconds. Starting the second timer at $$d-p$$ makes them tie. Starting it one millisecond later changes their order. The [clock proof](../../../../../Fox/Flow/Reduction.lean) checks that the samples preserve these comparisons for every possible delay.

This reduction covers two participants whose timers start only on leaving the fresh state. Staying in the same stage keeps its age.

The graph search can need every millisecond when three or more participants have timers, or when one of two participants can restart a timer. If it exceeds the 2,048 ms sampling limit, the configuration limit or the attempt limit, Vowfox tries [clock zones](../../semantics/time.md#clock-zones) for eligible flows. The ordinary commands select the method automatically.

## What if many cases share an agent?

[Shared](../../../../examples/shared.fox) offers two customer questions to the [retry process](../../../../examples/retry.fox). Only one participant can use the agent at a time. Start A in case 1. After 300,001 ms, A enters the human queue and frees the agent. B in case 2 can now start.

```sh
./vowfox check --verbose examples/shared.fox
```

The [two checks](../../language/flows.md#which-tickets-share-an-agent) rule out overlapping drafts for the named pair and show that a handoff is possible. A busy agent refuses a new request. The caller must try again. Nothing here guarantees that B gets the next turn.

## Try a million cases

Try the same checks for cases 1,000,000 and 2. Run these commands from a [source checkout](../checks/index.md#build-from-source). They put the modified flow and its dependency in a temporary directory.

```sh
work=$(mktemp -d)
cp docs/examples/retry.fox "$work/"
sed 's/2 cases/1000000 cases/g; s/\[1\]/[1000000]/g' docs/examples/shared.fox > "$work/shared.fox"
lake exe vowfox check --verbose "$work/shared.fox"
```

The last two lines show how the compiler checked the file.

```text
  1000000 cases checked with 2 slots ([1] = case 1000000, [2] = case 2)
  2 cases, clock zones over 48 control states
```

Slot 1 represents case 1,000,000. Slot 2 represents case 2. Each of the 48 rows stores participant records, undo stacks and journal credits. A row can cover many clock ages. Some rows may be unreachable. The checker verifies that a failure is reachable before reporting it. Symbolic reviews omit shortest paths.

To check the proof, continue in the same shell.

```sh
lake exe vowfox prove --out "$work/proof" "$work/shared.fox"
lake exe vowfox verify "$work/shared.fox" "$work/proof/Shared-Flow.lean"
```

Open `Shared-Flow.review.md` in the proof directory. Each assertion lists its original indices and the slots used to check it. In `Shared-Flow.lean`, `searchClaims` contains the smaller questions. Lean proves `hostVerified` and `batchesTotal` for the population in the original `claims`. The [cutoff proof](../../semantics/cutoffs.md#how-many-cases-does-a-check-need) explains why two slots suffice. A generated application still creates the full population when you call `start 1000000`.

## What happens if a retry needs a busy agent?

Now insert `offer A.Agent.Failed(ticket = "a", attempt = 1)` after the two offers. Run `check` again. A can enter backoff, another case can take the agent, and A's retry timer can expire while the agent is busy. The checker reports `capacity blocks expiry`. A blocked timer anywhere in the population fails the flow, even if the assertions mention other tickets.

## Read a timed failure

Start again from the [original Shared file](../../../../examples/shared.fox), without the failure event. Replace the checks with `check 2 cases always(not deadlock)`. A trace starts by taking one request and letting it time out.

```text
   = step 1: [1] +0 ms B.Customer.Ask(ticket = "b")
   = step 2: [1] +300001 ms B.after
```

Each delay advances the indicated case since its last step. Other cases keep their clocks. The checker reconstructs a path from the clock constraints and replays each step through the host before printing it. At the end all four participants are queued. The flow offers no human answer. For a blocked expiry, `blocked` shows the attempted input that failed after the successful steps.

With a reduced population, the trace uses the representative slots printed above it. A million-case check can have a two-slot trace. Some assertions, such as a false possibility claim, have no single failing path. Reconstruction also has its own limits of 64 slots, 4,096 control states and 64 steps. Missing diagnostics never change the verification result.
