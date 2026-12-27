---
title: Playground
description: Check a sample rule, try a change and download the result.
template: splash
prev: false
next: false
---

The [refund at the limit](playground.md?bug=limit) shows what happens when the desk automatically approves $50. The shop requires a manager for that amount. The report shows `Review` under `expected` and `Auto` under `found`. [The corrected rule](playground.md?example=limit) sends the claim for review.

[AI handoff](playground.md?example=handoff) sends a ticket to a person if the agent is unsure or stays silent for five minutes. The check covers both the change of state and the assignment.

The [simple examples](business-examples/index.md) and [advanced examples](advanced-examples/index.md) explain the decisions behind the sample files.

Reset restores the selected example. You can switch examples without losing edits until you leave the page. [How to read the result](docs/verification/checks/results.md#read-the-result).

Preview Lean generates a decision and checks source recovery for a single process. Look for `post`, `runTimed` or `postJournal`. Use the CLI for imports and flows. [Run the compiler locally](docs/verification/generated-code/generate.md#generate-and-recover-a-decision) to check the Lean proof.

Use sample data only. The first check sends the selected example to the server. After you edit it, Check and Preview Lean send the current file. [Check private rules on your computer](docs/verification/checks/index.md#install-vowfox).
