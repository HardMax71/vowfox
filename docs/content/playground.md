---
template: playground.html
title: Playground
description: Check a sample rule, try a change and download the result.
hide: [navigation, toc, footer]
---

In Refund limit, change `amount < 5000` to `amount <= 5000` on line 9. Leave the contract alone and choose Check.

Compare `expected` with `found`. The contract requires review, but the rule chooses automatic approval. Choose Go to line 9 to select the condition. Change `<=` back to `<` and check again. [How to read the result](../../docs/verification.md#read-the-result).

Reset restores the selected example. You can switch examples without losing edits until you leave the page. In [AI handoff](playground.md?example=handoff), remove `emit Human.Assign` from the timeout. Check again to see why a ticket could stay in the queue without anyone getting the assignment.

Preview Lean generates a decision and checks source recovery for a single process. Look for `post`, `runTimed` or `postJournal`. Use the CLI for imports and flows. [Run the compiler locally](../../docs/verification.md#generate-and-recover-a-decision) to check the Lean proof.

Use sample data only. The first check sends the selected example to the server. After you edit it, Check and Preview Lean send the current file. [Check private rules on your computer](../../docs/verification.md#install-vowfox).
