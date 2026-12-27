---
title: Who answers when the AI goes quiet?
sidebar:
  label: AI handoff
  order: 2
---

A support team gives an AI assistant five minutes to draft a reply. If it says it's unsure after ten seconds, there's no reason to wait another four minutes and fifty seconds. The ticket goes straight to a person.

A confident answer closes the ticket. If the agent stays silent past the deadline, the desk marks the ticket as queued and asks a person to take it. The check covers both actions. A ticket marked as queued could still sit unseen if the desk forgot to notify the team.

```fox
  in Waiting {
    on AI.Answer -> Done
    on AI.Unsure -> Queued emit Human.Assign
    after 5min -> Queued emit Human.Assign
  }
```

[AI handoff](../playground.md?example=handoff "after 5min -> Queued")

## What if the AI answers at exactly five minutes?

The [full support process](../playground.md?example=support) accepts a confident answer at exactly five minutes. A millisecond later the system assigns the ticket to a person first and refuses the late answer. The customer should get one reply.

The application has to wake the ticket when the wait expires. If nobody on the team answers, the ticket stays in the queue. Vowfox can check who gets the ticket and how many replies the process requests. It can't judge the answer itself.

## Can a person take over sooner?

Suppose a person already has the answer at minute four. In the full support process they have to wait for the handoff. The [takeover rule](../playground.md?example=intervention) lets them answer immediately. If the AI replies later, the ticket is already closed.

The team might try the AI again instead. With [one deadline for both attempts](../playground.md?example=deadline), a retry at minute four gets one minute. The [three-attempt example](../playground.md?example=retry) keeps track of which attempt each reply belongs to. An answer to the first request can't settle the third.
