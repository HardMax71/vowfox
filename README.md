<h1 align="center">
  <img src="docs/src/assets/fox.svg" width="88" height="88" alt=""><br>
  Vowfox
</h1>

<p align="center">
  <a href="https://github.com/HardMax71/vowfox/releases/latest"><img src="https://img.shields.io/github/v/release/HardMax71/vowfox?filter=v*&amp;label=Vowfox&amp;color=e55011" alt="Latest Vowfox release"></a>
  <a href="https://github.com/HardMax71/vowfox/releases/tag/monograph-v1.1"><img src="https://img.shields.io/badge/monograph-v1.1-466781" alt="Monograph v1.1"></a>
  <a href="https://github.com/HardMax71/vowfox/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/HardMax71/vowfox/ci.yml?branch=main&amp;label=build" alt="Build status"></a>
</p>

Vowfox checks business rules before you ship them. You write the rule and the outcome you expect in a `.fox` file, and it finds an input where they disagree. It also finds inputs where two rules overlap. Use it for approval limits, refunds, deadlines, retries, handoffs and duplicate events. Any application can send observations to the executable and read the complete decisions over standard streams. You can also print test cases for an existing service.

Try it in the [playground](https://vowfox-site.fly.dev/playground/) or run the [latest release](https://github.com/HardMax71/vowfox/releases/latest). It includes Z3, so there's nothing else to install. On Linux x86-64:

```sh
gh release download -R HardMax71/vowfox -p vowfox-linux-x86_64.tar.gz &&
gh release verify-asset -R HardMax71/vowfox vowfox-linux-x86_64.tar.gz &&
tar xzf vowfox-linux-x86_64.tar.gz && cd vowfox-linux-x86_64 && ./vowfox check examples/handoff.fox
```

Pack an approved policy once. Your application starts [`vowfox run`](runtime/), writes one JSON object per line to stdin and reads one reply per line from stdout. The bundle includes the full text of the process and its imports. A retry at five minutes can still succeed. One millisecond later the retry is refused, but the reply still contains the work requested by the timeout.

```sh
./vowfox pack examples/deadline.fox > deadline.turn &&
  ./vowfox run deadline.turn <<'JSON'
{"state":"Waiting","fields":{"attempt":1},"ageMs":300000,"event":"Desk.Retry"}
{"state":"Waiting","fields":{"attempt":1},"ageMs":300001,"event":"Desk.Retry"}
JSON
```

Vowfox v0.5.0 adds [proof checking at startup](runtime/#check-the-policy-when-opening-it). Inspect the public inputs with `vowfox describe --source FILE.fox`. For an already checked plan, deploy the `-worker` archive and the `.turn` file. The archive contains only the executable and licence notices. The application owns the integration. Test it against the [JSON Lines contract and transcripts](runtime/protocol/). The [Lean results](scientific-guide/uncertainty/decision-interface.md) cover ordinary decisions, journals and linked batches.

Use `vowfox diff approved.fox candidate.fox` to see which rules now apply, even when both versions still choose the same answer. The [worked examples](runtime/examples/) cover a change to an approval limit, a shared payment allowance, conflicting reports and a cancellation race.

Vowfox v0.4.0 requires [repacking existing bundles](runtime/#call-one-decision-from-any-language) as `vowfox.turn/3` because earlier flow checks could omit parenthesised child assertions. [`vowfox ask --auto`](docs/content/docs/verification/checks/commands.md#choose-the-next-question) generates questions from alternative policies. Record partial answers with their sources and keep unverified requirements visible. The [runtime](runtime/#a-bounded-clock-reading) also accepts bounded age readings and withholds a decision if the interval straddles expiry. Compare two [checkout flows](runtime/examples/#what-does-an-extra-minute-buy) with `vowfox diff` to see whether a late payment ships the order or sends it for reconciliation.

[`vowfox diff --exact`](docs/content/docs/verification/checks/commands.md#check-agreement-from-fresh) asks whether new cases behave alike. A job that predates both editions can have a different answer. [Review the live population](docs/content/docs/verification/checks/commands.md#review-a-complete-live-population) before switching. Publish the entire replacement atomically or keep the entire old edition.

A promise to increase a benefit can make an unchanged payment a violation. With [`migrate --review … --entitlements RIGHTS.fox`](docs/content/docs/verification/checks/commands.md#check-a-promised-change), an owner can specify how an integer amount may change on each request. The [three-member example](scientific-guide/uncertainty/entitlements/) shows one missed bonus blocking the whole edition.

For long histories, resume a [receipt journal](runtime/#resume-a-journal) or [linked flow](runtime/#resume-a-linked-flow) from a host-held checkpoint. A journal remembers which counts can be corrected. A flow remembers who holds shared capacity and which timer must fire next.

If you're a coding agent, [llms.txt](https://vowfox-site.fly.dev/llms.txt) has a check you can run with one curl call. The standard and proofs archives also have a [skill](https://github.com/HardMax71/vowfox/tree/main/skills/vowfox) and an [MCP server](https://github.com/HardMax71/vowfox/blob/main/integrations/vowfox_mcp.py) for agents, and the [compiler guide](https://vowfox-site.fly.dev/docs/verification/#use-a-coding-agent) shows how to set them up.

[Information and Decisions in Business Processes](scientific-guide/) studies what a process must remember to make the right decision. Chapter 11 works through seven Vowfox programs and their proofs. The [follow-up study](scientific-guide/uncertainty/) answers the book’s closing questions for explicit models of clock error, memory and policy discovery. The [engineering assessment](scientific-guide/uncertainty/assessment.md) traces the implications for Vowfox.

For verification work, start with the [theorem reuse guide](CONTRIBUTING.md). Use `lake test` for the proofs and `lake test -- --list` to see the discovered suites. The [testing guide](tests/README.md) covers CLI, protocol and package checks.

## Try a release review

Start with the [invoice replay](scientific-guide/uncertainty/replay/). The v0.5.0 archive includes four weighted event sequences from the BPI Challenge 2019 purchasing log. A proposed clearance rule disagrees with 17 of 168,180 strictly ordered items. Replay shows the first conflicting event. The purchasing team would have to explain why it happened.

### In development after v0.5.0

Use a [source build](docs/content/docs/verification/checks/index.md#build-from-source) for these examples. They cover separate questions about one change.

| Question | Check |
| --- | --- |
| Can overlapping calls explain both the reply and the retry? | [Replay the race](docs/content/docs/verification/checks/replay.md#can-overlapping-calls-explain-these-replies) with `replay --history`. |
| Which earlier inputs make two editions collect different fees? | [Replay the quote, discount and invoice](scientific-guide/uncertainty/invoices/README.md) from the saved case. |
| Can an edition replace a field with a stage name? | [Split a review round](docs/content/docs/verification/generated-code/migrate.md#split-a-state-by-a-stored-value) and check that appeals keep their deadlines. |
| Will a new balance representation preserve future work and undo? | [Review the entire roster](docs/content/docs/verification/generated-code/migrate.md#change-the-representation-of-a-live-case) against a symbolic map. [Follow a fresh case](scientific-guide/uncertainty/instalments/README.md) into either of two new stages. |
| Did the edit remove an alert and quietly change its contract? | [Protect the approved obligations](scientific-guide/uncertainty/settlement/) with `check --against`. |
| Can a 10,000-value quote policy be checked from fresh? | [Compare fields that always agree](scientific-guide/uncertainty/quotes/) and [rounded totals](runtime/tests/arithmetic.py). |
| Did the export lose the old spending limit twice? | [Compare a separate source](scientific-guide/uncertainty/quotes/#two-snapshots-can-lose-the-same-value) with `migrate --review … --against`. |
| Can two connected desks share a bench with other cases? | [Check groups of participants](scientific-guide/uncertainty/substitution/) while enforcing capacity across the whole population. |
| Can a deadline change after both clocks expire? | [Check the first turn](Fox/Equivalence/Overdue.lean) and [the next two reminders](scientific-guide/uncertainty/followup/). |

## What the application owns

Vowfox evaluates the supplied facts. The application stores the result, serialises competing changes, schedules wake-ups and delivers work. These require the application's transaction and failure guarantees. Automatic extraction of policy from application code is outside the project. Observed behaviour alone cannot identify what the owner meant to require. There are no maintained language-specific SDKs. The [executable protocol](runtime/protocol/) lets each team use its own types and process management. See the [integration boundary](docs/content/docs/scope.md#what-belongs-in-the-application).

## Changes in v0.5.0

**Breaking change.** The executable replaces the native library and supported host clients. [Move to JSON Lines](runtime/) with your existing `vowfox.turn/3` plans. The new `describe` command reports the wire version and the types a policy accepts.

Vowfox v0.5.0 adds [reversible changes to saved records](docs/content/docs/verification/generated-code/migrate.md#change-the-representation-of-a-live-case), [offline review](docs/content/docs/verification/checks/commands.md#recheck-a-replacement-offline) and [promises across groups or cumulative totals](scientific-guide/uncertainty/paired-credits.md). It can prove more cases involving overdue timers, complementary rounded fractions and [shared limits on live orders](scientific-guide/uncertainty/admission.md). `ask` also reports which confirmed facts each candidate gains or loses relative to the first file.
