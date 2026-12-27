---
title: Find the case your rules get wrong
description: Vowfox is a language and compiler for business processes, from AI handoffs and code merges to the factory floor. Write the rule and the outcome you expect, and it shows you a case where they disagree.
template: splash
prev: false
next: false
hero:
  actions:
    - text: Check a rule
      link: /playground/?example=handoff
    - text: Get started
      link: /get-started/
      variant: minimal
---

<section class="asks">

## What else can go wrong?

### AI and support

- [Who answers when the AI is unsure or takes longer than five minutes?](business-examples/handoff.md)
- [Which ticket gets the agent next?](business-examples/shared-agent.md)
- [The pickup text has no delivery receipt. Should the desk send an email too?](advanced-examples/twilio.md) <small>Twilio</small>

### Software

- [Revision 7 was approved, then someone pushed revision 8. Can it merge?](advanced-examples/github.md) <small>GitHub</small>
- [The seller deleted the photo. Can its thumbnail still show up?](advanced-examples/s3.md) <small>Amazon S3</small>

### Reviews and approvals

- [Can a second click count as a second vote?](business-examples/approvals.md)
- [Which drawing did the supervisor approve?](business-examples/approvals.md#which-drawing-did-the-supervisor-approve)

### Orders

- [Can two payment notifications trigger two shipments?](business-examples/shipping.md)
- [How long should the shop hold the last jacket while the bank processes the payment?](advanced-examples/stripe.md) <small>Stripe</small>

</section>

<section class="own">
<div>

## Run it on your own rules

Private rules stay on your computer. There are [builds for Linux and Apple silicon](docs/verification/checks/index.md#install-vowfox).

</div>

| Command | What it does |
| --- | --- |
| [`vowfox check`](docs/verification/checks/commands.md) | Finds a case where the rule and the expected outcome disagree. |
| [`vowfox replay`](docs/verification/checks/replay.md) | Runs a log of past work through the rule and shows where the answers differ. |
| [`vowfox prove`](docs/verification/lean/certificates.md) | Saves a proof that Lean, a separate proof checker, has accepted. |
| [`vowfox generate`](docs/verification/generated-code/generate.md) | Turns the rule into a Lean library. A source build can also make Python, Scala or Rust. |

```sh title="Linux x86_64" wrap hangingIndent=2
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz &&
cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```

</section>
