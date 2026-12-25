# Compiler guide

Run Vowfox locally to keep your rules on your machine. The examples below use the [refund process](../examples/refund.vow). See [how verification works](semantics.md) for the formulas behind the checks.

## Install Vowfox

The [Linux x86-64 release](https://github.com/HardMax71/vowfox/releases/latest) has two builds. The compact archive includes the examples, the Fox modules and Z3. It downloads about 65 MiB and unpacks about 220 MiB on first use. Checking a process or replaying a log needs no separate Lean installation.

Use a recent [GitHub CLI](https://cli.github.com/) to download a specific version. [Verify the release and the archive](https://cli.github.com/manual/gh_release_verify-asset) before extracting anything.

```sh
set -e
repo=HardMax71/vowfox
tag=v0.0.3
file=vow-linux-x86_64.tar.gz
gh release download "$tag" -R "$repo" -p "$file"
gh release verify "$tag" -R "$repo"
gh release verify-asset "$tag" "$file" -R "$repo"
tar xzf "$file"
cd vow-linux-x86_64
./vow --version
./vow check examples/limit.vow examples/handoff.vow
```

For `prove`, `verify` and `generate`, install [Elan](https://lean-lang.org/install/) and run `elan toolchain install "$(cat lean-toolchain)"` from the extracted directory. The compact executable selects that toolchain.

For offline proofs, download `vow-linux-x86_64-full` from the same release. Verify that file with `gh release verify-asset` before running `chmod +x vow-linux-x86_64-full`. Use `./vow-linux-x86_64-full` wherever the guide says `./vow`. This executable includes Lean and unpacks about 2.2 GB on first use. Both builds reuse files in your local data directory.

### Verify where a download came from

[GitHub locks the tag and assets](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases) when the release is published. A separate [build attestation](https://docs.github.com/en/actions/how-tos/secure-your-work/use-artifact-attestations/use-artifact-attestations) identifies the workflow and source commit that produced the file. To check both against the tag, run these commands from the download directory.

```sh
sha=$(gh api "repos/$repo/commits/$tag" --jq .sha) &&
gh attestation verify "$file" -R "$repo" --deny-self-hosted-runners \
  --signer-workflow "$repo/.github/workflows/ci.yml" \
  --source-ref refs/heads/main --source-digest "$sha"
```

The [release workflow](https://github.com/HardMax71/vowfox/blob/main/.github/workflows/ci.yml) compares the version in `lakefile.toml` with the latest release. When a new version is pending, the current `main` commit must pass both the compiler and documentation checks. Only the publishing job can write releases. It compares all six uploaded files with the build digests and verifies the signed release before marking it latest. When the [download instructions](https://github.com/HardMax71/vowfox/blob/main/.github/release-notes.md) change without a version bump, the job updates only the description of the matching latest release. The older `v0.0.1-alpha` predates these checks.

When upgrading to v0.0.3, regenerate proofs for processes with retries and any flows that use them. The checker can now ask different questions about the same source. Run `prove` or `generate` again before [verifying the new certificate](#run-a-check).

## Build from source

Install [Lean with Elan](https://lean-lang.org/install/) and [Z3](https://github.com/Z3Prover/z3/releases). Put the `z3` executable on your PATH. From the repository root, run the following commands. Elan reads the [pinned Lean version](https://github.com/HardMax71/vowfox/blob/main/lean-toolchain).

```sh
lake build
lake exe vow check --out /tmp/refund examples/refund.vow
```

Open `/tmp/refund/Shop_Returns.review.md` to see each decision alongside its requests and the contract that applies. In a copy of the refund process, change `amount < limit` to `amount <= limit` and run the check again.

Z3 looks for inputs that exercise or break a rule. To get a proof that Lean can check independently, use `prove`. The second command rechecks the saved proof against your current files without running Z3.

```sh
lake exe vow prove --out /tmp/refund examples/refund.vow
lake exe vow verify examples/refund.vow /tmp/refund/Shop_Returns.lean
```

`lake test` checks the examples, reproduces rule mistakes and asks Lean to reject altered proofs. It also checks replay and delivery retries with in-memory inputs.

## Run a check

From a [source checkout](#build-from-source), use `lake exe vow` in place of `./vow`. The commands that call Z3 or Lean directly use the source checkout and its development tools.

```sh
./vow --version
./vow parse examples/refund.vow
./vow check --out /tmp/shop examples/refund.vow
./vow prove --out /tmp/shop examples/refund.vow
```

| Command | What a successful run tells you |
| --- | --- |
| `parse` | The file follows the grammar. You can parse a library or a proposed language feature. |
| `check` | The declarations, rules, contracts and supplied examples passed their checks. Vowfox also explored the required histories or flow. |
| `prove` | Lean checked a certificate for the supplied files and the obligations derived from them. |
| `verify` | Lean rechecked the saved evidence against the current files, including dependencies and companion libraries. This command runs without Z3. |
| `replay` | The mapped outcomes and any recorded request lists agree on every included case. Check the warnings for missing data. |
| `migrate` | Two checked processes differ only by the specified state renames. |
| `generate` | Vowfox recovered the rules from the generated library and Lean checked the library's decisions. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

Add `--verbose` to `check` or `prove` to see the solver counts and how many event sequences the compiler explored. For flows, it lists the external inputs and the number of reachable configurations or [clock zone control states](#how-do-several-timers-interact). When the compiler can check a large population with a few cases, it also shows [which slots represent which cases](#what-if-many-cases-share-an-agent).

```sh
./vow check --verbose examples/refund.vow
```

The compiler writes results to standard output and errors to standard error. Redirected errors use plain text. Set `NO_COLOR=1` to turn off highlighting in the terminal.

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. To compare that snapshot with the files on disk, run the following command.

```sh
./vow verify examples/refund.vow /tmp/shop/Shop_Returns.lean
```

`verify` reads [saved answers](../Fox/Certificate/Replay.lean) from the first line of each process certificate. It rebuilds the questions from the current Fox files, checks each witness against its question and asks Lean to prove each exclusion. For a flow, keep the participant certificates beside the flow proof. Vowfox reconstructs the flow and rechecks the assertions too.

Vowfox runs Lean only on files it writes in a temporary directory. It compares all the saved Lean files with those files byte for byte. Editing a comment, an import, a participant or a generated library can invalidate a proof. Use the same toolchain for both runs. Certificates from v0.0.1 lack the saved answers. Run `prove` or `generate` again to replace them.

When you use `--out`, Vowfox tracks the files it published for that input in a hidden `.vow-*` index. A new check or proof clears the previous report and evidence for the same path before reading the input. A failed generation clears its earlier application pair. Use separate directories for independent runs that share module names. Keep the index with the files.

## Read the result

<span id="what-the-compiler-checks"></span>
The following examples use the [full refund process](../examples/refund.vow).

With the original refund file, `./vow check examples/refund.vow` prints one line.

```text
ok  examples/refund.vow  (25/25 routes fully covered, 1 example passed)
```

A route pairs a stage with an event. Here, five stages including a fresh claim and five events give 25 routes. Each has a contract that specifies the full decision. The example checks one sequence of events.

The refund file checks several claims about the same payment.

| Question | Where to look |
| --- | --- |
| Who reviews a refund at the limit? | [RequireReview](../examples/refund.vow) covers every amount at or above the saved limit. |
| Can a claim ever reach that situation? | The `AtLimit` cover asks for a sequence starting with a fresh claim. |
| What if a manager approves twice? | The `RepeatedApproval` example replays those particular events. |
| Could any sequence request payment twice? | The `OnePayment` contract counts payment requests across the whole case. |
| Has the bank paid? | The refund file stops at the payment request. [Credit](../examples/credit.vow) also records a matching bank receipt. |

### When a rule breaks a contract

[Open the faulty rule in the playground](../docs/content/playground.md?bug=refunds) or change `amount < limit` to `amount <= limit` in a copy of the [refund file](../examples/refund.vow). Leave the contract alone.

One possible result is a one-cent claim with a one-cent limit.

```text
error[contract]: rule violates `RequireReview`
  --> examples/refund.vow:16:7
   |
16 |       when amount <= limit -> Requested emit Refunds.Pay(amount)
   |       ^^^^^^^^^^^^^^^^^^^^
   = input: Pending(amount = 1, limit = 1) + Inspector.Passed
   = expected: Review(amount = 1), no requests
   =    found: Requested, request Refunds.Pay(amount = 1)
   = contract: examples/refund.vow:35
   = help: check which branch should handle equality. `<=` includes it.
   = note: this check starts from any record with valid field values
```

Start at line 16, column 7. The underlined condition includes the exact limit, so the shop would request payment. The contract on line 35 requires review. If the contract matches the shop's policy, change `<=` back to `<`.

A process check considers every record that fits the types. A shop may still have claims open under earlier rules. A reported record might be impossible to create from a fresh claim today. Use a cover to look for a way to reach it.

### What does partial coverage mean?

<span id="why-a-passing-check-can-have-warnings"></span>

Run `./vow check --out /tmp/shop examples/credit.vow`. In the [bank transfer](../examples/credit.vow), all written claims pass. Five routes still leave some inputs or decisions open.

```text
partial  examples/credit.vow  (1/6 routes fully covered, 1 example passed)
warning: contracts leave some decisions open on 4 routes
warning: some inputs have no contract on 1 route
```

Open `/tmp/shop/Billing_Credits.review.md` and look at the protection column. For example, what should happen if the bank reports a payment before the desk approves a transfer? The rule refuses it with `OutOfOrder`. No step contract requires that refusal.

Each row lists the prior record, input, condition, decision, requests in order, applicable contracts and source lines. The compiler splits a row when different contracts apply to different inputs.

| Protection | What to review |
| --- | --- |
| Exact | The required reason or the complete record and request list. Check the requirement with the policy owner. |
| Partial | An applicable contract leaves some part of the answer open. Could a different amount or an extra request still pass? |
| Missing | No step contract applies. Is a refusal intentional? |

One pair of state and event can have both partial and missing inputs. The report gives examples of each gap. `contracts complete` makes gaps fail the check. The proof covers the obligations the process declares. Optional coverage probes in the report can expose gaps even when the file passes.

Use `./vow check --strict FILE.vow` in CI. It rejects missing or partial step coverage, unreachable branches and unresolved reachability warnings. For flows, it also requires an assertion and checks the participants. Ordinary `check` lets you work on an incomplete file and reports `partial` with warnings.

`prove`, `generate` and `verify` apply the same checks as `check --strict` by default, including every participant of a flow. To work with a draft, add `--allow-partial` to each command. For example, the following commands report `partial proof` and show that only one of six routes has a complete contract.

```sh
./vow generate --allow-partial --out /tmp/credit examples/credit.vow
./vow verify --allow-partial examples/credit.vow /tmp/credit/App_Billing_Credits.proof.lean
```

A broken requirement still fails. Use `contracts complete` to make coverage a written requirement. Lean checks the individual coverage and reachability questions used for diagnostics too. The compiler decides which diagnostic questions to ask. To require a particular reachable outcome in the proof, write a `cover`.

Try replacing both payment amounts in [Billing](../examples/billing.vow) with a constant 100. The two example invoices both cost 100. The first and subsequent invoice contracts require the actual amount for every accepted bill, so a bill for 1 exposes the mistake.

### Can the process reach this rule?

A route can have an exact contract even when nothing leads into its stage. The [reachability check](../Fox/Check/Reachability.lean) starts at `fresh` and follows enabled commits. It warns about unreachable states, explicit branches and named step contracts. With `--verbose` you can also see reachable stages without outgoing commits. A completed order often belongs on that list.

The search stops after 2,000 probes or when a [symbolic expression grows too large](#will-a-customer-get-an-answer). Disconnected stages can still be ruled out. When the search runs out of room or may need journal adjustments, unresolved cases get an inconclusive warning. These diagnostics leave the exit status of ordinary `check` unchanged. Add a [cover](language.md#can-this-case-happen) and run `prove` to require a witness in the certificate.

### Exit status

| Exit status | Meaning |
| --- | --- |
| 0 | The selected command succeeded. |
| 1 | The compiler rejected the input or found a failed obligation. |
| 2 | The command or its arguments were invalid. |
| 3 | The question remains open. Check for unsupported features, exhausted search, solver failure or an unsuccessful proof. |

For multiple files the command returns the highest status. A failed search for a proof can leave a claim open even when the rules are correct.

## Replay recorded work

The [shipping process](../examples/replay/orders.vow) requests one shipment per order. The [event map](../examples/replay/orders.json) says a payment should commit. The [log](../examples/replay/orders.jsonl) contains one retry and one second payment.

```sh
./vow replay --out /tmp/recorded examples/replay/orders.vow examples/replay/orders.json examples/replay/orders.jsonl
./vow check /tmp/recorded/Orders_Shipping.replay.vow
```

The first command exits with status 1. Order O1 repeats the same delivery. Order O2 has a new delivery ID and the process refuses it. Replay groups the first disagreement in each case by stage, port and outcome, with a shortest observed prefix for each group. The output file contains only distinct matching examples. Choose a new directory for another run.

Supply one JSON object per line. Give each case a unique `key` and an `events` array in time order. Each event needs a `name`, a nonnegative `atMs` and the port's named `fields` if any. Use strings for keys and choice labels, JSON booleans for flags, and integers for whole amounts and instants. Supply a decimal with the declared number of fractional digits. A pricing input can use `{"price":100.00,"tier":"Regular"}`. Keep that precision when exporting JSON. An optional positive `weight` counts equivalent cases. The [loan](../examples/replay/loans.jsonl) and [invoice](../examples/replay/invoices.jsonl) fixtures use aggregate counts, synthetic keys and relative times.

To check what the process asked another system to do, add `requests` to an event. Here the process must request shipment of the order that was paid.

```json
{"name":"paid","delivery":"a","atMs":0,"fields":{"order":"O1"},"requests":[{"port":"Warehouse.Ship","fields":{"order":"O1"}}]}
```

Vowfox compares the entire list in order, including repeated requests and every typed field. Use `"requests":[]` when you observed no work, including on a duplicate delivery. Omit the field when the log only records the outcome. Replay warns about missing lists on matching cases when the process declares a sink. If a timeout runs before an incoming event, list its requests first, followed by the event's requests. A late reply can be refused even though the timeout assigned the case to a person.

The shipping contract requires one request on payment. A limit of `at most 1` alone would also allow zero. Neither the contract nor a matching request log establishes that the warehouse shipped the order. For that, record a separate receipt.

In the map, give each label a port. Use `wake` for a timer observation. The default `expect` is `commit`, which accepts any committed state. You can require a particular destination state, `reject Reason`, or `idle` for a wake.

`vow replay` can read a different outcome for each occurrence of an event. A bank may report the wrong amount first and correct it later. Map the label with `{"label":"refunded","port":"Bank.Refunded","expect":"recorded"}` and keep the same name on both events.

```json
[
  {"name":"refunded","atMs":300005,"fields":{"order":"B","amount":10.00},"outcome":"reject WrongAmount","requests":[]},
  {"name":"refunded","atMs":300006,"fields":{"order":"B","amount":19.99},"outcome":"Refunded","requests":[]}
]
```

With `recorded`, each event needs a concrete `outcome`. Supply the destination state, a refusal the port can return, or `idle` on a wake. The event after an overdue timer records its own outcome and both sets of requests. A fixed mapping refuses an `outcome` field. On a duplicate delivery, repeat the original outcome with an empty request list.

Choose `ties` as `ordered` to trust the supplied order or `exclude` to skip tied cases. Choose `missing` as `error` or `exclude` for incomplete, unmapped or out-of-order observations. Exclusions have separate counts and reasons. With `replay --strict`, any exclusion fails a comparison before matching cases are exported. If no case can be compared the result is inconclusive.

The host owns one durable record per case key. Set `caseField` to a fixed key such as `order` to check the routing of events carrying that field. Keep the same `delivery` ID within a case on a transport retry. Reusing an ID with changed content is a disagreement. A new business attempt gets a new identity and passes through the process rules. Use an [exchange](../examples/retry.vow) to refuse stale replies. Replay does not import journals or undo commands.

### What do tied timestamps hide?

The [review rule](../examples/replay/invitations.vow) allows one invitation per paper. In the [PM4Py reviewing sample](https://github.com/process-intelligence-solutions/pm4py/blob/4129361f7b1a4ddd60128a55e999cff0566e463e/tests/input_data/reviewing.csv), all 100 cases record `invite reviewers` twice. In 98 cases at least two events share a timestamp. The [weighted example](../examples/replay/invitations.jsonl) uses two short synthetic sequences to reproduce those counts. The tie comes *after* the second invitation in the example.

Run each comparison separately. Both return status 1.

```sh
./vow replay examples/replay/invitations.vow examples/replay/invitations.json examples/replay/invitations.jsonl
sed 's/"ordered"/"exclude"/' examples/replay/invitations.json > /tmp/exclude.json
./vow replay --strict examples/replay/invitations.vow /tmp/exclude.json examples/replay/invitations.jsonl
```

| How to handle ties | Matched | Disagreed | Excluded |
| --- | ---: | ---: | ---: |
| Keep the supplied order | 0 | 100 | 0 |
| Skip the whole case | 0 | 2 | 98 |

The filter discarded 98 disagreements. Every remaining case still disagrees. Use `ordered` only when the source gives you a reliable order. A timestamp alone cannot tell you whether two invitations are retries.

### Replay a cancellation

The [fulfillment process](../examples/replay/fulfillment.vow) models one parcel and one payment per order. It assumes the warehouse accepts the shipment request immediately. [Shopify distinguishes two cases](https://help.shopify.com/en/manual/fulfillment/fulfilling-orders/app-fulfillment#canceling-fulfillments). A merchant can cancel directly before acceptance. This example starts with the second case, where the warehouse must respond to a cancellation request.

The [event map](../examples/replay/fulfillment.json) reads the shop's decisions from [eight synthetic orders](../examples/replay/fulfillment.jsonl). Each order records the exact warehouse, review and payment requests. The shop allows two cancellation attempts and gives each five minutes. These limits and the full refund rule belong to this example.

```sh
./vow replay --strict --out /tmp/fulfillment examples/replay/fulfillment.vow \
  examples/replay/fulfillment.json examples/replay/fulfillment.jsonl
./vow check --strict /tmp/fulfillment/Orders_Fulfillment.replay.vow
```

Expect eight matches, two duplicate deliveries and no exclusions.

| Order | What to look for |
| --- | --- |
| A | A repeated payment requests no extra shipment. The parcel ships before the stop confirmation arrives. |
| B | A person confirms the stop. A duplicate confirmation requests no extra refund. The bank must confirm the full $19.99. |
| C | The first attempt's reply arrives during the second. The correct reply arrives exactly five minutes after the retry, so no review is due. |
| D | The warehouse confirms the stop one millisecond past the deadline. The turn requests `Desk.Investigate`, `Desk.Close`, then `Payments.Refund`. |
| E | A stale refusal leaves the second timer running. The shop refuses a reviewer's confirmation for the previous attempt. |
| F | After two refusals the shop declines another cancellation and accepts shipment. |
| G | Shipment closes an open review. A later confirmation cannot trigger a refund. |
| H | An ordinary order ships without a cancellation. |

[Shopify documents that webhooks can arrive out of order](https://shopify.dev/docs/apps/build/webhooks). A delivery ID identifies a transport retry. The pair `(order, attempt)` identifies a cancellation and its review across distinct messages. The integration must supply that pair and authenticate the sender. The process assumes a stop confirmation is accurate. It cannot settle conflicting evidence about where the parcel is.

The `StopWaiting` claim assumes the host delivers timers. It guarantees a way out of `Cancelling` even if the warehouse stays silent. The order can still wait indefinitely in `Review` or `Refunding` if nobody responds.

In a copy of the log, change only the amount on B's `Payments.Refund` request from `19.99` to `10.00`. Replay should flag that order even though the state is still `Refunding`. Keep the two decimal places. The exported examples use integer cents.

To check the exported examples in Lean, run `lake exe vow prove --strict --out /tmp/fulfillment/proof /tmp/fulfillment/Orders_Fulfillment.replay.vow`. The examples contain the decisions after replay has removed duplicate deliveries. The proof covers those decisions. The JSON importer and the accuracy of the original log remain outside the proof.

### Compare a policy with a log

Both of these commands return status 1. Each log records some decisions that the proposed policy refuses. The counts come from the supplied case weights.

```sh
./vow replay examples/replay/invoices.vow examples/replay/invoices.json examples/replay/invoices.jsonl
./vow replay examples/replay/loans.vow examples/replay/loans.json examples/replay/loans.jsonl
```

| Example | Matched | Disagreed | First disagreement |
| --- | ---: | ---: | --- |
| [Invoice clearance](../examples/replay/invoices.vow) | 168,163 | 17 | 14 cases cleared before the goods receipt and 3 before the invoice entry. |
| [Loan offers](../examples/replay/loans.vow) | 2,932 | 843 | The customer accepted the older of two open offers. |

The loan log has no request lists. Replay can compare which offer the process accepts. It cannot tell whether the process issued the same ledger request as the original system. These counts describe the sample logs only.

## Rename a live state

```sh
./vow migrate examples/upgrade/before.vow examples/upgrade/map.vow examples/upgrade/after.vow
```

The [map](../examples/upgrade/map.vow) changes `Waiting` to `Submitted`. Omitted states keep their names. Both processes must pass their checks. After resolving imports, the declarations, fields, rules, deadlines and annotations must match under a one-to-one rename. A field can change names if its value, type and position stay the same.

```sh
./vow migrate examples/rates/before.vow examples/rates/upgrade.vow examples/rates/after.vow
```

The [pricing map](../examples/rates/upgrade.vow) renames `Priced(lane, price)` to `Quoted(service = lane, price)`. An explicit payload map copies every field once in declaration order. Rename shared fields consistently across states. The checker rejects a change to the threshold, choice order, price scale or public message shape.

Apply the reported rename to the current record and saved records together. Preserve the entry time, attempt IDs, delivery IDs, pending work and journal receipts. Do not replay an opening request. The [Lean transport](../Fox/Migration.lean) proves that an inverse rename restores the saved data. The command checks compatibility and leaves storage untouched.

## Will a customer get an answer?

```sh
./vow prove --out /tmp/support examples/support.vow
./vow prove --out /tmp/support examples/countdown.vow
```

In [Support](../examples/support.vow) the first promise is to stop waiting for the agent. It depends on timer delivery. The second is to request a reply. It also depends on a person answering the ticket. Neither promise establishes that the customer received the message.

A fair event must eventually commit if it stays continuously available. The checker looks for an eligible payload using saved fields and values at the ends of the declared ranges. In [Countdown](../examples/countdown.vow) a tick carrying 3 is refused, while 5 works. The proof must cover every accepted value. It also checks that the assumptions allow a continuation.

A countdown can start at 100,000 and pause indefinitely between ticks. Vowfox can prove progress without trying every starting value. It checks that pauses never increase the budget and every accepted tick either finishes the case or reduces the budget. A nonnegative budget cannot decrease forever.

For cycles the checker looks for a common fair event throughout a group of stages or a fair timer in one stage. A timer can interrupt the availability of an ordinary event. Where necessary the checker tries the sum of integer fields as a decreasing quantity. To bound requests it computes an allowance for each stage and checks how every decision spends it.

Undo can increase a counter. The proof for edited histories therefore uses a separate argument. It allows valid adjustments within a stage and restoration across reversible decisions. Neither operation retracts work already requested. This covers more changes than a real stack or journal permits. The checker can return inconclusive when it needs a tighter description. Covers and progress sources still need a witness without edits.

A cover needs one witness. If a counter starts at zero and the only way to close a case is to count up to 85, the checker can follow all 85 increments. It evaluates each known sum as it goes. At a given depth the checker can keep one copy of each identical symbolic record and condition.

Suppose the opening amount is zero or one and each step doubles it. After thirteen steps the amount is \(8192x\), where \(x\) is the opening amount. The checker stores the multiplier once. A step that can only leave the record unchanged still counts as a witness to that decision. Repeating it opens no new choices, so the search can stop following the zero branch.

For a conditional update such as `n + (if n == 0 then 1 else n)`, copying the previous expression into each occurrence of `n` can triple its size at every step. The witness search gives large saved values a name and adds an equation defining each one. [Lean checks](../Fox/History/Model.lean) that a satisfying assignment reconstructs the same record.

### How many retries can I check?

In the [cancellation example](#replay-a-cancellation), a warehouse refusal can arrive before the timeout or during review. Either way, the next cancellation gets a higher attempt number. The checker uses that fact to [prove that the shop never reuses a number](semantics.md#numbered-attempts) and stays within the request limit. The attempt field can have a different name between requests.

With the retry rules and contracts extended to eight attempts, direct search used to run out of paths. With the same two covers for the second attempt, `check --strict --verbose` now visits 21 history prefixes at two, eight and 64 attempts. The separate reachability check still has to reach the last refusal to exercise the branch that stops retries. It can reuse a previous visit when the record and the constraints on its values agree.

If the numbers decrease or the checker cannot establish the bound, it can compare the actual keys along each history. Undo and journal adjustments need the separate argument above. Direct search allows 2,000 prefixes and candidates. A path condition or saved field can grow to 4,096 expression nodes, including equations for saved values. The reachability check has its own budget of 2,000 probes. Exhausting a budget leaves the corresponding question inconclusive.

## What does a flow check cover?

```sh
./vow prove --out /tmp/shipping examples/dispatch/flow.vow
lake env lean /tmp/shipping/Dispatch-Flow.lean
```

Open `/tmp/shipping/Dispatch-Flow.review.md`. The [dispatch flow](../examples/dispatch/flow.vow) has separate checks for one and two cases. Each row describes a reachable arrangement of the participants, a shortest way to get there and the possible next steps. A two-case check covers two cases. [Declare the population you need](#what-if-many-cases-share-an-agent) even when the compiler can use a smaller search.

One successful batch is one step. The host processes internal deliveries in order. A refused internal delivery or a forbidden arrangement fails the check. Exceeding capacity blocks a batch. A blocked expiry is an error.

Only the selected case's clocks advance. Within that case, the earliest overdue timer takes priority and declaration order breaks ties. The scheduler drains pending expiries before accepting new work in any case. A successful expiry remains visible even if the following ordinary input is refused.

A refused external event, a blocked attempt and an idle wake-up add no step. A successful decision that saves the same state does. With no successor the last arrangement repeats indefinitely. An unfinished arrangement with no successor is a deadlock. Flow assertions assume no fairness.

| Assertion | Question |
| --- | --- |
| `possible(P)` or `EF(P)` | Can some path reach P? |
| `always(P)` or `AG(P)` | Does P hold throughout every path? |
| `eventually(P)` or `AF(P)` | Must every path reach P? |
| `EG(P)` | Can P hold forever on some path? |
| `AX(P)` or `EX(P)` | Does P hold at every next step or at some next step? |
| `AU(P,Q)` or `EU(P,Q)` | Must every path, or can some path, reach Q with P holding at every earlier step? |

Use `Pack.Waiting[2]` to select the second case. `finished` covers the population and `finished[2]` covers one case. A participant can finish only where no ordinary commit, timer, commitment or exchange remains pending.

After applying the [case cutoff](semantics.md#how-many-cases-does-a-check-need), the graph search allows 2,000 configurations, 100,000 batch attempts per graph and 256 deliveries per batch. [Storage limits](#why-did-the-flow-check-stop) also apply to wide populations. If the checker exhausts the available searches, the result is inconclusive.

Each accepted endpoint has a budget of 2,048 distinct payloads per configuration. For keys, what matters is which values are equal. With no saved keys or fixed offers, five key fields have 52 possible equality patterns. Eight have 4,140 and exceed the budget. The checker keeps every numeric value in range. An unrestricted instant also exceeds the budget. An `offer` fixes a payload and narrows the claim.

[Flow edits](language.md#can-someone-change-a-decision) are separate steps. Each participant keeps its own undo stack, up to 256 saved records. A reversible commit saves the previous record and an irreversible commit clears the stack. The checker refuses to mark a stage as finished while an exposed undo is available.

For journals, the [participant](../Fox/Flow/Participant.lean) keeps the amounts on live receipts in order. Receipt 1 is the newest live receipt in that revision. Equal amounts still have separate positions. The graph considers fresh, authorized submissions at the current revision. The host must map positions to actual receipt IDs and authenticate the actor. To check IDs, revisions and retries in an actual log, use `Audit.replayJournal`.

Consider two participants. The first can save any amount from 1 through 316 and finish. The second can accept one fixed offer and finish. Either can go first. There are 634 configurations, including the fresh case. Once the first participant finishes, the [successor check](../Fox/Flow/Host.lean) rules out all 316 further inputs to it together, even while the second participant is still active. The host can still receive and refuse those inputs.

The [graph checker](../Fox/Flow/Graph.lean) compares destinations in traversal order when possible. If several inputs reach the same destination, it checks membership in both directions.

### How do several timers interact?

Three customers ask for help. Can the first ticket go to a person while the other two still wait for AI? Run the [three reviews](../examples/reviews.vow) with [Support.Triage](../examples/support.vow) in the same directory.

```sh
./vow check --verbose examples/reviews.vow
./vow prove --out /tmp/reviews examples/reviews.vow
./vow verify examples/reviews.vow /tmp/reviews/Reviews-Flow.lean
```

The answer is yes. Start A, wait one second, then start B and C. At 300,001 ms after A started, A is overdue. B and C have each waited 299,001 ms. The example admits only incoming questions, so it makes no claim that anyone will answer.

The second assertion asks whether A in case 1 can wait for a person while B in case 2 waits for AI. The cases share no capacity, so Vowfox builds one table of 71 control states and reuses it for both cases. Listing every pair would take 5,041 rows. Try changing both the case count and B's index to 1000000. Only two cases appear in the assertion, so the same 71 rows suffice.

A single five-minute timer needs two samples, now and the first millisecond after the deadline. In [Parallel](../examples/parallel.vow), two AI reviews can start independently. Suppose the first timer will expire in \(d\) milliseconds and a new one would run for \(p\) milliseconds. Starting the second timer at \(d-p\) makes them tie. Starting it one millisecond later changes their order. The [clock proof](../Fox/Flow/Reduction.lean) checks that the samples preserve these comparisons for every possible delay.

This reduction covers two participants whose timers start only on leaving the fresh state. Staying in the same stage keeps its age.

The graph search can need every millisecond when three or more participants have timers, or when one of two participants can restart a timer. If it exceeds the 2,048 ms sampling limit, the configuration limit or the attempt limit, Vowfox tries [clock zones](semantics.md#clock-zones) for eligible flows. The ordinary commands select the method automatically.

### What if many cases share an agent?

[Shared](../examples/shared.vow) offers two customer questions to the [retry process](../examples/retry.vow). Only one participant can use the agent at a time. Start A in case 1. After 300,001 ms, A enters the human queue and frees the agent. B in case 2 can now start.

```sh
./vow check --verbose examples/shared.vow
```

The [two checks](language.md#which-tickets-share-an-agent) rule out overlapping drafts for the named pair and show that a handoff is possible. A busy agent refuses a new request. The caller must try again. Nothing here guarantees that B gets the next turn.

Try the same checks for cases 1,000,000 and 2. Run these commands from a [source checkout](#build-from-source). They put the modified flow and its dependency in a temporary directory.

```sh
work=$(mktemp -d)
cp examples/retry.vow "$work/"
sed 's/2 cases/1000000 cases/g; s/\[1\]/[1000000]/g' examples/shared.vow > "$work/shared.vow"
lake exe vow check --verbose "$work/shared.vow"
```

The last two lines show how the compiler checked the file.

```text
  1000000 cases checked with 2 slots ([1] = case 1000000, [2] = case 2)
  2 cases, clock zones over 48 control states
```

Slot 1 represents case 1,000,000. Slot 2 represents case 2. Each of the 48 rows stores participant records, undo stacks and journal credits. A row can cover many clock ages. Some rows may be unreachable. The checker verifies that a failure is reachable before reporting it. Symbolic reviews omit shortest paths.

To check the proof, continue in the same shell.

```sh
lake exe vow prove --out "$work/proof" "$work/shared.vow"
lake exe vow verify "$work/shared.vow" "$work/proof/Shared-Flow.lean"
```

Open `Shared-Flow.review.md` in the proof directory. Each assertion lists its original indices and the slots used to check it. In `Shared-Flow.lean`, `searchClaims` contains the smaller questions. Lean proves `hostVerified` and `batchesTotal` for the population in the original `claims`. The [cutoff proof](semantics.md#how-many-cases-does-a-check-need) explains why two slots suffice. A generated application still creates the full population when you call `start 1000000`.

Now insert `offer A.Agent.Failed(ticket = "a", attempt = 1)` after the two offers. Run `check` again. A can enter backoff, another case can take the agent, and A's retry timer can expire while the agent is busy. The checker reports `capacity blocks expiry`. A blocked timer anywhere in the population fails the flow, even if the assertions mention other tickets.

### Read a timed failure

In [Shared](../examples/shared.vow), replace the checks with `check 2 cases always(not deadlock)`. A trace starts by taking one request and letting it time out.

```text
   = step 1: [1] +0 ms B.Customer.Ask(ticket = "b")
   = step 2: [1] +300001 ms B.after
```

Each delay advances the indicated case since its last step. Other cases keep their clocks. The checker reconstructs a path from the clock constraints and replays each step through the host before printing it. At the end all four participants are queued. The flow offers no human answer. For a blocked expiry, `blocked` shows the attempted input that failed after the successful steps.

With a reduced population, the trace uses the representative slots printed above it. A million-case check can have a two-slot trace. Some assertions, such as a false possibility claim, have no single failing path. Reconstruction also has its own limits of 64 slots, 4,096 control states and 64 steps. Missing diagnostics never change the verification result.

### Why did the flow check stop?

Start with the message and the [exit status](#exit-status). A failed assertion or a blocked expiry gives status 1. An exhausted search gives status 3 and leaves the question open.

| Question or change | What the compiler checks |
| --- | --- |
| `possible(A.Queued[3] and B.Trying[2] and A.Queued[1000000])` in Shared | Three named cases need three slots. This search uses 256 control states. |
| `always(not finished[2])` in Shared | One case is named. Two slots let the checker also look for a blocked expiry. |
| `possible(finished)` in Shared | Fails. Only questions are offered, so neither participant can reach a finish. The checker uses two slots to cover expiry errors. |
| `possible(deadlock)` in Reviews | One independent case can get stuck waiting for a human. The same can happen in every case. |
| `always(not deadlock)` in Shared | Fails. Once all requests time out, no human answer is offered. Two slots suffice, including one for the holder of the agent. |
| `possible(A.Trying[1000000] and possible(B.Trying[2]))` | Both steps need a witness on a path. Two slots suffice. |
| `EX(A.Trying[1000000])` | An unnamed case could act first. The checker reserves one slot for it. |
| `always(A.Trying[2] implies possible(A.Queued[2]))` in Shared | Three slots cover the named case, an agent holder and a case with overdue work. |
| `AG(Pack.Waiting[2] implies EF(Pack.Ready[2]))` in Dispatch after removing the bench limit | Without timers or shared resources, other cases cannot block this one. One slot suffices. |

In [Dispatch](../examples/dispatch/flow.vow), try `check 1000000 cases AG(EF(finished))` and `check 1000000 cases AF(finished)`. Both pass. The first check asks whether everyone can still finish from each reachable state. It takes two slots and eight configurations. The second asks whether every path finishes. It takes three slots and twenty configurations. A worker that can loop forever would change the [second answer](semantics.md#must-every-path-finish).

The placement of `and` matters. With `possible(P) and possible(Q)`, each part can use its own path. The checker keeps the indices from both parts. Write two separate `check` lines to give each part its own cutoff. Use `possible(P and Q)` when both conditions must hold at the same time.

In [Dispatch](../examples/dispatch/flow.vow), replace the checks with `check 1000000 cases possible(Pack.Waiting[1000000])`. Try six benches, then 64. Both runs explore one slot and three configurations. Dispatch has no timers. In a timed flow the checker also needs room for a blocked expiry, so a large capacity can still exhaust the budget. See the [bound and its proof](semantics.md#how-many-cases-does-a-check-need).

With overlapping timers, the checker can also use [clock zones](semantics.md#clock-zones). When it needs the full population, [symmetry reduction](semantics.md#shared-capacity-and-symmetry) can still combine rows that differ only by a swap of unnamed cases and their timers.

A wide population can fit when few states are reachable. For example, a terminal graph with 128 cases has one row. The checker counts the slots it needs after reduction. A row of 128 cases uses 128 slots.

| Search | Budget |
| --- | --- |
| Initial population | 100,000 participant records |
| Graph | 128,000 slots across all configurations |
| Candidate populations from one row | 6,400,000 slots |
| Clock table | 100,000 candidate decisions, 100,000 new rows and 6,400,000 slots beyond the initial row |
| Clock fixed point | 64 rounds, one zone per row and 4,096 extra zones across the table |
| Independent [products of case sets](semantics.md#independent-cases) | 4,096 products. For \(k\) cases the predecessor calculation reserves \(k^2\) slots, up to 262,144. |

Identical records in one clock row share the cost of a decision. A budget message means the search stopped before it could decide the assertion.

## Generate and recover a decision

The compiler generates a Lean library and a companion proof. Keep imported libraries next to the process. Recovery expands the selected declarations under their local names. The recovered file uses integer minor units, zero-based choice labels, inlined policies and expanded collection fields. Comments retain the original scale, label order and policy definitions. Use `--against` to check those declarations against the original source.

```sh
./vow generate --out /tmp/shop examples/refund.vow
./vow verify examples/refund.vow /tmp/shop/App_Shop_Returns.proof.lean
./vow extract --against examples/refund.vow /tmp/shop/App_Shop_Returns.lean > /tmp/Recovered.vow
./vow check /tmp/Recovered.vow
```

Keep `App_Shop_Returns.lean` and `App_Shop_Returns.proof.lean` together. The proof includes the emitted definitions and compares the adjacent file with the saved text on replay. To try the decision, append the following examples to a separate copy of the library.

```lean
open App_Shop_Returns
example : runCase (.S_Pending 4999 5000) .E_Inspector_Passed =
    some (.commit .S_Requested [.W_Refunds_Pay 4999]) := by rfl
example : runCase (.S_Pending 5000 5000) .E_Inspector_Passed =
    some (.commit (.S_Review 5000) []) := by rfl
example : runCase .S_fresh (.E_Desk_Open 0 5000) = none := by rfl
```

`runCase` returns `none` for a field outside its range. A valid input returns either a refusal with its reason or a commitment with the saved record and ordered requests. Constructor arguments follow declaration order, with fixed fields first. The host must preserve the identity of keys and supply each field in the correct position.

For a timed process, generate [Support](../examples/support.vow) and call `runTimed state ageMs input`. Supply elapsed milliseconds since stage entry. Use `none` for a wake and `some event` for an external message. The host can schedule the first overdue millisecond using `delayMs`.

```lean
open App_Support_Triage
example : runTimed (.S_WaitingForAI 1) 300000 none = some [] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_WaitingForHuman 1) [.W_ReviewQueue_Assign 1],
          .reject "OutOfOrder"] := by rfl
```

Persist the ordered results together. A late refusal leaves the earlier escalation in effect. Keep the entry time on a same-stage update. A new stage starts at the time of the turn. An invalid input or an injected expiry returns `none`.

### Connect your own service

[HandoffHost](../examples/HandoffHost.lean) connects the [AI handoff](../examples/handoff.vow) to an in-memory ticket store. Run it from a source checkout after `lake build`.

```sh
lake exe vow generate --out target/handoff examples/handoff.vow
lake env lean -o target/handoff/App_Help_Handoff.olean target/handoff/App_Help_Handoff.lean
lake env bash -c 'LEAN_PATH="$PWD/target/handoff:$LEAN_PATH" lean --run examples/HandoffHost.lean'
```

The example opens a ticket, accepts the timeout before a late AI answer and retries the same delivery. Only one human assignment remains in the outbox.

Supply two functions to [`Runtime.Adapter`](../Fox/Application/Runtime.lean). `load` reads one case or returns the generated `initial` store. `commit` receives the key, expected revision, next store and optional wake time. Save the store, its outbox and the wake time in one conditional transaction. A missing wake cancels the previous timer. Return false on a revision conflict. The caller gets `StaleRevision` and can reload the case.

Call `adapter.submit machine key command` to process a delivery. Your application owns authentication, persistence, the scheduler and the worker that drains the committed outbox. The demo uses a single thread. In a separate Lean project use the same `lean-toolchain` and declare the Vowfox checkout as a Lake dependency so Lean can import `Fox.Application.Runtime`.

### Save a decision and its work together

Start with `initial`. Call `post store id revision now input` with a delivery ID, the current revision, a monotonic time in milliseconds and `.event e`, `.wake` or `.undo`. The [runtime](../Fox/Application/Runtime.lean) applies a due expiry first. An undo restores the last reversible record. Publication in [Budget](../examples/budget.vow) clears the undo stack.

On success the result contains the answers and the next store. Save the whole store only if the previous revision still matches. Every processed delivery consumes its ID, including an ordinary refusal or an early wake. A retry of that ID returns `Duplicate`. The outbox retains the requests in order, including repeated identical requests. The theorem `Runtime.posts_sound` proves that this order survives any number of turns and that a processed ID stays blocked after later posts. Use the case key and position in that list to identify each request. The host must persist the store, schedule wake-ups and handle delivery retries.

[Printing](../examples/printing.vow) uses `postJournal book id revision command`. Begin with an empty `Journal.Book`. An ordinary command carries a record with its fields in declaration order. Adjustments supply the operation, actor, receipt and amount. Authenticate the actor before submission. Only accepted journal entries advance the revision. Save the returned book and any work together.

To replay a process, pass the ordered list of `Runtime.Command` values to `Runtime.replay machine initial`. The result includes the final store and the requests from each turn. Use `Delivery.requests encode batches` to number those requests and [compare the receiver's receipts](semantics.md#delivery-after-a-crash) with the replay. Use the same payload encoding as the sender.

If several requests were in flight, call `Delivery.resume model key encode save update start batches ack sent rows`. The sender supplies the numbers acknowledged and sent. The receiver supplies its ordered receipts. On success, persist the restored inbox and acknowledgement count together, then send the pending requests in order. Use `Delivery.identify model key` to recover each request ID.

`Runtime.nextWake machine store` gives the first millisecond when the timer is overdue. For journals and flows, [`Audit.replayJournal` and `Audit.replayFlow`](../Fox/Application/Audit.lean) check the commands supplied by the host.

### Generate a flow

```sh
./vow generate --out /tmp/dispatch examples/dispatch/flow.vow
./vow verify examples/dispatch/flow.vow /tmp/dispatch/App_Dispatch_Flow.proof.lean
./vow extract --against examples/dispatch/flow.vow /tmp/dispatch/App_Dispatch_Flow.lean
```

Call `start n` with a population size declared in the file. The previous name `startIndexed n` also works. The result is `some state` for a supported size. The application creates all \(n\) cases even when the proof used two slots.

1. Call `state.availableAt i dt`. Case indices start at zero in the host, so Fox case 2 is index 1. The elapsed time \(dt\) is in milliseconds. If a case already has overdue work, only its expiry at zero delay is available.
2. Pick an attempt and call `state.dispatch attempt`. The [runtime](../Fox/Flow/Runtime.lean) validates its index, saved fields, clocks and input.
3. On `.ok (some commit)`, keep `commit.state` and deliver `commit.work` in order. A refusal or an ordinary request blocked by capacity returns `.ok none`. Keep the old state in that case. An invalid attempt or a blocked expiry returns an error.

One batch changes one case. The runtime subtracts that case's previous resource use, adds its new use and checks whether it has another expiry pending. This avoids scanning all other cases. Keeping old versions of the array alive can still cause a copy on update. Lean proves that `Runtime.availableAt_eq` and `Runtime.dispatch_eq` preserve the [host's](../Fox/Flow/Host.lean) choices and results, including errors.

When updating an existing caller, read the array from `state.population`. The generated functions `available state i dt` and `dispatch state attempt` use the index. To work with an array directly, use `Fox.Flow.Host.availableAt boundModel population i dt` and `Fox.Flow.Host.dispatch boundModel population attempt`. These calls scan for overdue cases and [count resource holders](../Fox/Flow/Batch.lean) on demand.

Keep the participant certificates alongside the flow proof. Extraction prints the flow file and `--against` compares the participants and their imports as well.

### Compare recovered rules

For a single process, the [reader](../Fox/Application/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. The [roundtrip theorem](../Fox/Application.lean) establishes successful independent recovery of the normalized process whenever generation succeeds. A contract describes intent and can change without altering a handler. Use `--against` to detect such changes, or `verify` for the exact snapshot.

A generated flow library constructs `boundModel` from [typed declarations](../Fox/Flow/Builder.lean). The [independent reader](../Fox/Application/FlowExtract.lean) reads participants, links, restrictions, inputs and `claims` from those declarations. It can recover the flow tokens without any comments. Comments preserve spaces, the author's comments and the exact participant and library files. The [driver](../Fox/Application/Flow.lean) regenerates the module to check the worker definitions and host adapter. The theorem `flow_roundtrip` covers both the reader and the driver.

Try changing `.capacity "Agent" 1` to `.capacity "Agent" 2` in a copy of the Shared library. Plain `extract` prints `capacity Agent 2`. With `--against`, it reports the mismatch. Running `check` on the changed flow finds the overlapping drafts. Use `verify` to check a saved proof against the intended source.

The reader recognizes earlier generated libraries with the array host, including those that used `fox_flow`. It checks the original adapter before returning the source. Regenerate the library to get indexed dispatch by default. Standalone proof files still use `fox_flow` to reconstruct the model. An application proof instead checks the library's executable model against the original Fox files.

## What does Lean prove?

The compiler generates the proof. A person still has to decide whether the contracts describe the right policy.

`check` evaluates batches of history formulas directly when every value is known. It sends symbolic integer constraints to [Z3](../Fox/Check/Solver.lean), then evaluates returned assignments against the actual formulas. It relies on Z3 to rule out violations. Identical formulas in one batch share a solver query. A five-second timeout can therefore affect several named claims. The report lists each one. The saved script and certificate retain every obligation. With `prove`, Lean checks the witnesses and proves the exclusions. A saved certificate needs the matching Vowfox library and Lean toolchain. It needs no running solver.

Open the saved certificate and look for the theorem you want to check. Process theorems are in the `Generated` namespace. The [certificate generator](../Fox/Certificate/Generate.lean) writes the proof for your file. The links below lead to the general results it uses.

| Result | What it establishes |
| --- | --- |
| `exactInput`, `sourceDerived`, `bound` | The embedded UTF-8 lines agree with the byte snapshot. The [parse trees](../Fox/Syntax/Derivation.lean) consume those tokens under the checked grammar. [Binding](../Fox/Certificate/Source.lean) reconstructs the process, history policy and extension queries. |
| `sameQueries`, `evidence`, `verified` | The evidence covers the reconstructed [obligations](../Fox/Decision/Obligations.lean). The [soundness theorem](../Fox/Decision/Soundness.lean) gives one enabled answer on each admitted input, with field bounds, invariants and step contracts checked. |
| `sourceDecision`, `execution` | The separately interpreted handlers agree with the checked decisions. The [interpreter](../Fox/Decision/Replay.lean) returns the answer of the typed program. |
| `extensionsVerified`, `journalVerified` | [Extension checks](../Fox/ExtensionProof.lean) cover [exchanges](../Fox/Extension/Exchange.lean), [commitments](../Fox/Extension/Commitment.lean) and [journal adjustments](../Fox/Extension/JournalProof.lean). For a journal, replay checks the supplied histories, entry IDs, revisions and accounting. |
| `historyVerified`, `editsVerified` | [Search](../Fox/History/Soundness.lean) and [induction](../Fox/History/Cycle/Induction.lean) establish covers, request limits, attempt key uniqueness and progress under the stated assumptions. [Edit proofs](../Fox/History/Cycle/Projection.lean) relate accepted posts and restorations to that history model. |
| `batchesTotal`, `hostVerified` | Lean transfers batch safety and the assertion results from `searchClaims` to the [declared populations](semantics.md#how-many-cases-does-a-check-need). |
| `graphExact`, `assertionsVerified`, `searchVerified` | The [flow graph](../Fox/Flow.lean) covers the specified successful batches. The [transfer proof](../Fox/Flow/Transfer.lean) carries the assertions over to the host model for the explored populations. |
| `controlsChecked`, `zonesChecked`, `searchVerified` | Lean reconstructs the guards and decisions, checks the assertions and proves that they hold on host paths for each explored population. The proof covers [joint tables](../Fox/Flow/Zone/Bridge.lean), [symmetry reduction](../Fox/Flow/Zone/Orbit.lean) and [independent cases](../Fox/Flow/Zone/Composition.lean). |
| `batchesChecked`, `searchTotal` | The [batch proof](../Fox/Flow/Zone/Safety.lean) rules out errors on every permitted attempt at every reachable state. A refusal remains a valid result. |
| `payloadCoverage` | Every valid input has a [representative](../Fox/Flow/Dispatch.lean) that preserves numeric values, fixed keys and all key comparisons with other fields and saved keys. |
| `delayAgrees`, `timedAgrees`, `storedTimer` | The timer table matches the source and a [timed turn](../Fox/Timed.lean) processes expiry before a late message. |
| `examplesVerified` | Lean replays every declared example from its specified starting record. |
| `runEncoded` | Encoding the generated answer gives exactly the result of `decideStep` on the bound program. |
| `postVerified`, `postJournalVerified` | Process turns preserve reachability, invariants and outbox order. Journal submissions preserve consistency from a consistent book. |
| `replayVerified` | Replaying an accepted command log from the initial store yields a reachable, valid record, the exact ordered requests and distinct processed IDs. |
| `deliveryVerified` | After a successful replay and receipt check, the receiver state follows from applying the recorded prefix of the outbox in order. The last acknowledgement may still be in flight. |
| `resumeVerified` | The recovered receipts and pending requests account for the entire replayed outbox. Retrying a recorded delivery leaves the restored inbox unchanged. |
| `clockCoverage`, `schedulerExact` | The sampled delays preserve expiry and priority, including ties with a second timer that can start during the wait. |
| `dispatchStep`, `Host.dispatch_eq` | A successful dispatch is a permitted step. The [host proof](../Fox/Flow/Host.lean) shows that checking the selected attempt gives the same answer as looking it up in the full list. |
| `acceptsExactly`, `runAgrees` | The emitted library accepts precisely the typed inputs. On every such input its answer agrees with the source, including fields, reasons and ordered work. |

The checks depend on choosing the right files and on the definitions of the grammar, types and binding. A successful proof does not establish that the written rules reflect a real agreement. The host must authenticate sources, order events for each case, persist the record and work together, deliver requests and wake waiting cases. Checking a receipt cannot establish that the bank sent it.

## Where does proof time go?

After `lake build`, compare `time lake exe vow check examples/refund.vow` with `time lake exe vow prove --out /tmp/shop examples/refund.vow`. To measure Lean alone, replay the saved certificate from the repository root.

```sh
lake env lean --profile -j1 -DElab.async=false /tmp/shop/Shop_Returns.lean
lake env lean -j1 -DElab.async=false -Dtrace.profiler=true \
  -Dtrace.profiler.output.pp=true -Dtrace.profiler.output=/tmp/shop/profile.json \
  /tmp/shop/Shop_Returns.lean
```

The first command reports time spent elaborating definitions, executing tactics and checking proofs. The second saves a trace for [Firefox Profiler](https://profiler.firefox.com/). It can contain source text and example data. Keep private traces local. One thread and sequential elaboration make it easier to attribute costs. Use ordinary `prove` runs for end-to-end comparisons.

For a process, look for `sourceAccepted` and `checked` in the trace. The first checks the parse trees against the grammar and the bytes verified by `exactInput`. The second checks each state and event pair against the local rules and postconditions.

For a flow, profile the participant certificates and the file ending in `-Flow.lean` separately. In a graph proof, `graphChecked` verifies the successors and `flowChecked` checks the temporal assertions. In a clock zone proof, look for `controlsChecked`, `batchesChecked` and `zonesChecked`. A slow proof of any of these claims can dominate a run even when Z3 answers quickly.
