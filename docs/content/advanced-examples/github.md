---
title: GitHub approvals after a new push
sidebar:
  label: GitHub merge checks
  order: 5
---

A reviewer approves revision 7 of a pull request. The build passes. Just before the bot asks GitHub to merge, someone pushes revision 8. The next build passes too. Is revision 8 ready?

[GitHub’s branch protection settings](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches) let a team dismiss stale approvals when a change affects the diff and require status checks before merging. This team wants one approval and one successful build for the same revision.

## Which evidence survives the push?

Revision 8 still needs its own approval. The bot clears both results when it learns about a newer revision. Review and build can then finish in either order.

| What the bot sees | What it does |
| --- | --- |
| Revision 7 has approval and a passing build. | Allow a merge request for 7. |
| Revision 8 arrives before the request. | Wait for a new approval and build. |
| The build for 8 passes. An approval for 7 arrives late. | Keep the build result for 8. Refuse the stale approval. |
| The reviewer approves 8. A queued command still names 7. | Refuse that command. Only a command for 8 can request the merge. |

[Merge checks](../playground.md?example=github "require event.revision > state.revision")

## What if a change arrives after the request?

The check covers the bot up to its first merge request. The host assigns increasing revision numbers to changes, associates each result with the correct revision and checks reviewer eligibility. This example assumes a passing result and approval remain valid until the revision changes.

The repository still needs to enforce its rules when it receives the request. The [merge API](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request) accepts the expected head SHA so a request for an older head can fail even if the bot has yet to see the push.
