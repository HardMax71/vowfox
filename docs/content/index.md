---
title: Check your business rules
description: Vowfox finds cases where your rules would let a refund skip approval or send a customer two replies. You can try both without connecting a payment system or a help desk.
template: splash
prev: false
next: false
hero:
  title: Check your<br>business rules
  tagline: Vowfox finds cases where your rules would let a refund skip approval or send a customer two replies. You can try both without connecting a payment system or a help desk.
  image:
    file: ../public/assets/leap.svg
  actions:
    - text: Get started
      link: /get-started/
    - text: Open playground
      link: /playground/
      variant: minimal
      icon: right-arrow
---

<section>

## Does a refund at the limit need approval?

The shop requires a manager’s approval for refunds of $50 or more. The returns desk automatically approves refunds up to and including $50.

Both rules agree at $49.99 and $50.01. At **exactly $50**, the desk skips the manager.

Choose **Check** to see the mistake. Switch from **Auto** to **Review** to check the corrected rule. The file uses cents, so $50 appears as `5000`.

[How does Vowfox check this?](../../docs/semantics.md#from-a-rule-to-a-counterexample)

</section>

[Refund limit](playground.md?bug=limit "when amount < 5000")
