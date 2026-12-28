---
title: Test a service you wrote yourself
sidebar:
  label: Test your own service
  order: 7
---

Your returns service already exists, and nobody wants to replace it with generated code. You still want to know whether it follows the [refund rules](../../../../examples/refund.fox). `cases` prints those rules as test cases in JSON, and a short test in your own language runs the service against them.

```sh
./vowfox cases examples/refund.fox > refund.cases.json
```

The command came after v0.1.0. Until the next release, [build from source](index.md#build-from-source) to get it.

## Write the test

[refund.ts](../../../../examples/typescript/refund.ts) is a small service written by hand. It has its own names, such as `paid` where the rules say `Requested`. The [test](../../../../examples/typescript/refund.test.ts) translates the names, calls the service and compares the results.

```ts
for (const { name, steps } of cases)
  test(name, () => {
    for (const { request, expect } of steps) {
      const claim = claims[request.state](request.fields)
      const action = actions[request.event.port](request.event.fields)
      if (expect.decision === "invalid") {
        assert.throws(() => handle(claim, action), RangeError)
        continue
      }
      const outcome = handle(claim, action)
      assert.deepEqual(outcome.claim, claims[expect.state](expect.fields))
      const payments = expect.requests.map(({ fields }) => fields.amount)
      assert.deepEqual(outcome.payments, payments)
      assert.equal(outcome.refused, expect.reason)
    }
  })
```

`claims` and `actions` are the translation, one line per state and per event. Node 24 runs the test without a build step.

```sh
node --test examples/typescript/refund.test.ts
```

All 33 cases pass. Now change `claim.amount < claim.limit` to `<=` in the service. Three cases fail, because the service pays a claim at the limit and the rules send it to a manager.

Commit the JSON file next to the test. When the policy changes, print the file again and the diff shows which answers moved.

## Read a case

A case has a name and a list of steps. This is one of the refund cases, a claim exactly at the limit. We left out `answers`, `stack` and the time fields.

```json
{
  "name": "Pending on Inspector.Passed limits 1",
  "steps": [{
    "nowMs": 0,
    "request": {
      "state": "Pending",
      "fields": {"amount": 50000, "limit": 50000},
      "event": {"port": "Inspector.Passed", "fields": {}}
    },
    "expect": {
      "decision": "commit",
      "state": "Review",
      "fields": {"amount": 50000},
      "requests": []
    }
  }]
}
```

`request` and `expect` have the same fields as the input and output of [`decide`](commands.md#try-one-decision). `expect` holds the state after the step and every request the step makes, in order. A refusal has a `reason`. When `decision` is `invalid`, a field is outside its range and the service should refuse the input.

Each step carries the full state before the event, so you can test a function that takes the state as an argument. If your service keeps its own state, use the cases whose first `state` is `fresh`. Their steps follow on from each other, as in the examples in the `.fox` file.

Decimal amounts are strings such as `"42.00"`. An `instant` field can go up to 2<sup>63</sup>, and `JSON.parse` in JavaScript rounds whole numbers above 2<sup>53</sup>.

## Test a deadline

In the [deadline example](../../../../examples/deadline.fox), an agent has five minutes to answer. The cases include an answer at 300000 ms and one at 300001 ms.

`nowMs` is the time since the start of the case, so set your test clock to it before each step. `ageMs` is the time spent in the current state, and `wakeInMs` says when the service should wake up next. The event `"wake"` means the timer fires and no message arrives.

A late message can do two things in one step. At 300001 ms the timer moves the ticket to `Queued` and assigns a person, then the agent's answer is refused with `Closed`. `decision` is `reject`, but `state` and `requests` still show the handover. `answers` lists both in order.

## What the cases cover

You get the examples from the file and a case for each branch Vowfox finds an input for. Every range gets both ends and the value just outside each end. A comparison gets values on both sides of its limit, as long as the ranges allow them. A [rounding](../../language/values.md#can-a-rule-work-out-a-3-fee) gets the last amount before the result changes and the first one after. In a state with a deadline, every message arrives once on time and once a millisecond late.

Passing them doesn't prove the service correct. A mistake that only shows up for one amount in the middle of a range can get through. With one rounding inside another, the outer one often hides a wrong inner one, and the cases may not have the amount that shows it. Some cases start from a state that fits the rules but that no customer may ever reach.

`cases` works on one process and needs [complete contracts](results.md#what-does-partial-coverage-mean). It refuses linked flows and processes with a journal, so use [replay](replay.md) for those.
