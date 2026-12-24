---
template: playground.html
title: Playground
description: Check a sample rule, try a change and download the result.
hide: [navigation, toc, footer]
---

In **Refund approval**, change `amount < limit` to `amount <= limit` on line 16. Leave the `RequireReview` contract alone. Choose **Check** to see [why the refund fails](../../docs/verification.md#read-the-result).

**Reset** restores the selected example. Switch examples to keep your edits until you leave the page. Try **AI and human review** to see [who answers after five minutes](../../docs/language.md#who-answers-after-five-minutes).

**Preview Lean** generates a decision and checks source recovery for a self-contained process without undo or journals. For timed processes, look for `runTimed`. [Run the compiler locally](../../docs/verification.md#generate-and-recover-a-decision) to check the Lean proof.

Use sample data only. The first check sends the selected example to Fly.io. After you edit it, **Check** and **Preview Lean** send the current file. [Check private rules on your computer](get-started.md#try-it).
