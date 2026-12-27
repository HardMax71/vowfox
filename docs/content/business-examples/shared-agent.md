---
title: Who gets the agent next?
sidebar:
  label: Sharing one agent
  order: 3
---

Two customers ask for help. One AI agent can draft only one reply at a time. While the first draft is in progress, the service refuses the second request. Five minutes and one millisecond after the first draft starts, the service requests a human review. The agent can now take the second request if the caller tries again.

The [shared agent example](../docs/verification/flow-checks/shared.md#what-if-many-cases-share-an-agent) checks that the two drafts can't overlap and that this handoff can happen. You can ask the same questions about tickets 2 and 1,000,000. Run the example locally because it uses two files.

## Does the first customer in line go next?

If three customers try again at once, any of them might get the agent. To promise service in arrival order, the desk needs to remember who is waiting.

This smaller example shows how a queue works within one case. It holds two entries. When 4 arrives before 7, the desk takes 4 first and leaves 7 in the queue.

[A two-entry queue](../playground.md?example=queue "on Input.Pop {")

The queue and the shared agent are separate examples. The [queue guide](../docs/language/collections.md#which-item-comes-next) explains how the desk keeps the entries in order.
