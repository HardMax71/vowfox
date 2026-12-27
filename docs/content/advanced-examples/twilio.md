---
title: Twilio delivery reports for a pickup message
sidebar:
  label: Twilio delivery reports
  order: 4
---

A shuttle operator texts a passenger the pickup point. Ten minutes later, the desk still has no delivery receipt. Should it email the same directions?

[Twilio distinguishes sending from delivery](https://www.twilio.com/docs/messaging/guides/outbound-message-status-in-status-callbacks). A message can reach `sent` and later become `delivered` or `undelivered`. [Status callbacks can arrive out of order](https://www.twilio.com/docs/messaging/guides/track-outbound-message-status).

## When should the desk send an email?

If ten minutes pass without a final report, the operator opens an investigation. Only a failure report for that message triggers an email.

| Reports in the order the desk receives them | Result |
| --- | --- |
| Delivered, then sent | Keep the delivery receipt. Ignore the older update. |
| Sent at minute nine, delivered just past minute ten | Open the investigation, then close it. Send no email. |
| No receipt for eleven minutes, then two failure reports | Close the investigation and request one email. |
| A failure report for another passenger’s message | Leave this investigation open. |

[Pickup directions](../playground.md?example=twilio "after 10min -> Investigating")

## What if the final report never arrives?

The check requires the desk to leave the waiting stage if the application delivers the timer. An investigation can stay open indefinitely. The process requests at most one investigation and one email per message.

The example starts when the operator has a Twilio message ID. The application maps `failed` and `undelivered` to `Unsuccessful`. The first matching final report wins. The operator would need a separate policy for conflicting final reports. A delivery receipt alone cannot establish that the passenger read the directions.
