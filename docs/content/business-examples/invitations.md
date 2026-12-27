---
title: Did the editor invite a second reviewer?
sidebar:
  label: Reviewer invitations
  order: 8
---

An editor proposes a rule that allows one invitation per paper. After the first invitation, the editor can record activity on the paper. The system refuses a second invitation. This rule passes every check in the file.

[Reviewer invitations](../playground.md?example=invitations "start Editor.Invite -> Started")

## Why does every paper in the log disagree?

All 100 papers in the sample log have two entries for “invite reviewers”. The editor might have invited several reviewers, replaced someone who declined or retried the same invitation. The log lacks an invitation ID that could distinguish a new request from a retry.

The [replay report](../docs/verification/checks/recorded-cases.md#what-do-tied-timestamps-hide) shows how easy it is to miss the pattern. If we skip papers where two events share a timestamp, 98 disagreements disappear. Both remaining papers still have a second invitation.
