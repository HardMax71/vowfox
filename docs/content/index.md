---
title: Find the case your rules get wrong
description: A refund limit changed. Which open claims get a different answer? Vowfox checks written business rules, compares two versions and shows the events that make them disagree.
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

### Release reviews

- [Two policies agree on new jobs. Which old job would get a different price?](docs/verification/checks/commands.md#review-a-complete-live-population)
- [Which 17 invoice histories would this rule stop?](docs/verification/checks/replay.md#reproduce-a-disagreement) <small>BPI Challenge</small>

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
| [`vowfox diff --exact`](docs/verification/checks/commands.md#check-agreement-from-fresh) | Compares decisions from fresh and reports the limits of the check. |
| [`vowfox replay`](docs/verification/checks/replay.md) | Runs a log of past work through the rule and shows where the answers differ. |
| [`vowfox prove`](docs/verification/lean/certificates.md) | Saves a proof that Lean, a separate proof checker, has accepted. |
| [`vowfox run`](docs/verification/checks/commands.md#run-a-checked-process) | Reads one decision per line and returns the state and work to save. |

```sh title="Linux x86_64" wrap hangingIndent=2
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz &&
cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```

</section>
