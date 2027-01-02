# How far can a migration review reach?

31 December 2026 · [Eight-page note](preservation.pdf) · [Lean reuse](lean-reuse.md) · [Review protocol](../../docs/content/docs/verification/generated-code/migrate.md)

A filing of 778 stores 7,780 units. Seven payments later a clerk tries to accept it. The old rule commits. The candidate refuses with `Manual`. The policies agree on the first eight calls, so a search that stops there cannot explain why the roster should stay put.

There are two different decisions to justify. One concrete difference can stop a release. To approve a release we need agreement on every admitted continuation from **every** reviewed case, under the stated preservation contract. The first experiment improves the explanation when a proof fails. The second proves a running payment promise even when exact totals keep growing.

## Finding a late difference

### Count a repeated input

Given a pair of saved records, pick one rule on each side for the same ordinary call. Both commits keep their respective stages. The current deadlines agree, the age is still admissible, and both rules agree on reversibility. Allow only updates of the form $x_j \gets x_j + v_j$ with a constant signed integer for each field. At least one field must change. The two sides can have different fields and increments. The payload, if any, is the same at each repetition.

1. Guess each increment by evaluating the update with zero inputs. Require [affine equality](../../Fox/Equivalence/Affine.lean) against the full expression on all assignments. This rejects a reset to zero, doubling, or adding a varying event field. Other calls can still appear in the prefix and suffix.
2. With the two records written jointly as $x$, substitute $x+iv$ at repetition $i$. Let $B(i)$ include both input domains, both selected guards, the exact forward conversion of the committed record and agreement of all emitted work in order. A valid run with $k$ repetitions needs $B(i)$ at **every** index $0\le i<k$.
3. Propose a count using the prefix conditions, the two endpoints and the ordinary continuation constraints. Solve for the original filing, count and suffix together. Each subsequent payload keeps its own slot. A bisection tries to shorten the explanation for that particular path.
4. Evaluate $B$ throughout the proposed interval in Lean. On a failure at $j$, let $d=k-1-j$. For a revised count $n$, require
   $$
   (n\le j\ \lor\ B(j))\ \land\ (n\le d\ \lor\ B(n-1-d)).
   $$
   The second check follows a failure near the end even when the solver changes the starting balance. A shorter run that never visits the position remains possible.
5. Expand the input word. Starting at the actual saved age, [run both typed machines](../../Fox/Migration/Distinguish.lean), then [replay the concrete requests](../../Fox/CLI/LiveLayout.lean). A disagreement must survive both checks. A failed or missing model, a missed branch or an exhausted budget gives no permission to replace any case.

For a reversible payment the suffix may pop earlier records. If it has at most $h$ slots, the proposal requires at least $h$ repetitions and supplies the top $h$ frames at indices $k-1,\ldots,k-h$. This deliberately loses some shorter candidates. Every reported replay uses the full stack, including frames that predate the run. A nonreversible commit clears it. During the run the stage never changes, so no reset is inferred. An overdue case has to take its wake first.

### Which parts carry proofs?

| Claim | Evidence and scope |
| --- | --- |
| An accepted increment yields the stated next field value | [`shift_step`](../../Fox/Migration/Iteration.lean) uses `Affine.sound`. A value at one index is the premise. |
| A full check covers every index. A refinement excludes the failed assignment and preserves every valid run of the selected pair. | [`checked_iff`, `cut_excludes`, `cut_valid`](../../Fox/Migration/Iteration.lean). Other choices of rule need separate searches. |
| Expansion replaces one slot with exactly the requested number of calls within the limit. | [`expanded_length`](../../Fox/Migration/Accelerate.lean). Invalid positions and implausibly large counts are rejected before replication. |
| Two adjacent runs satisfy all guards in the chosen model, and expansion increases the length by the two counts less two slots. | [`intervals` and `expanded_length`](../../Fox/Migration/RunPair.lean). Neither proves completeness of the candidate search. |
| A separating word refutes continuation safety for the supplied typed models under unrestricted inputs. | [`Distinguish.refutes`](../../Fox/Migration/Distinguish.lean). The executable also requires a public replay. The theorem does not prove a JSON parser or the search strategy correct. |
| All reviewed IDs must pass before replacement. | [`LiveLayout.converted`](../../Fox/CLI/LiveFrames.lean) connects the supplied rows, typed installation proposal and successful reissue for explicit conversions. The host supplies the independent roster, freshness, trusted elapsed times and atomic installation. |

The choice of paths, scheduling of solver queries, derivation of the symbolic stack and reporting code are implementation choices. Their coverage is not proved. This distinction also applies to a solver answer of unsatisfiable. A proof of unsatisfiability for a single question leaves unasked questions open.

### Results on the same fixtures

Build `e8512c4` used one slot per call. Build `2b5d635` permits one slot to contain a run. Counts are logical questions including prefix checks. They do not measure solver processes or elapsed time. The baseline returned `inconclusive` in every row below. Each row with a witness now returns `retained` and no replacement.

| Saved case and change | Earlier questions | Total now | Of which counted | Actual witness |
| --- | ---: | ---: | ---: | --- |
| Fresh, filing scaled by ten | 253 | 315 | 62 | File, seven payments, accept |
| Fresh, reversible payments | 512 | 438 | 54 | Same nine calls, seven stack entries before acceptance |
| 7,785 at the deadline, reversible | 409 | 361 | 16 | Twelve payments, accept |
| Current balance 3, previous balance 7,785 | 473 | 413 | 42 | Undo, twelve payments, accept |
| 7,785 at the deadline, changed escalation | 46 | 59 | 13 | Twelve payments, then wake after 1 ms |
| 8,123 at the deadline | 46 | 65 | 19 | 350 payments, accept |
| 8,284 at the deadline | 46 | 65 | 19 | 511 payments, accept |
| 8,285 at the deadline | 46 | 430 | 384 | Inconclusive. Supplied call 513 distinguishes the editions. |
| 7,793, blocked at 7,776 | 46 | 442 | 396 | Inconclusive after 13 refinements |
| 7,792 already overdue by 1 ms | 1 | 1 | 0 | Inconclusive. The wake takes the case to `Done`. |

A control with unchanged obligations and a valid state split remains `eligible`. A changed saved value on a different case stops review before search. The [earlier roster test](../../runtime/tests/preimages.py) puts 513 identical cases before a distinguishing one. Repeated roots share diagnostic work. A distinct root beyond the first 512 can still be missed.

For the blocked payment, the proposed balances before the first and last payments are 7,793 and 7,774. Both pass. Payment 18 starts at 7,776 and is refused, so the proposed twentieth payment cannot reach its target. The original experiment blocked **every** path to the exception from fresh. Source reachability failed before live review. The revised control permits a fresh filing of 7,773 and starts the reviewed case at 7,793. This isolates continuation search from source coverage.

A full replay of the seven positive fixtures contained 921 calls and 1,842 packed replies. A separate input stream on the two packed policies established the 513-call counterexample. In the 351- and 512-call cases the count cost the same number of questions. Replay and report size still grow with the number of calls. Storing all intermediate stack snapshots can take quadratic space.

### Which path gets a question?

In the [comparison](../../runtime/tests/scheduling.py), a sensitive case can be the last of 128 distinct records. It can also sit behind 24 irrelevant ways to increase the balance. Declaration order used to decide whether the search ever asked about acceptance. Moving that port last hid a real loss even with a single saved case.

[The scheduler](../../Fox/CLI/Counterexample.lean) shares 512 questions between ordinary paths and counted paths. It lets inexpensive ordinary levels run first. Once 256 ordinary questions have been asked, the next ready counted level can go first. If a repeat is available, the ordinary allowance is 384 questions, less whatever has already been spent on ordinary paths. The 128 reserved questions govern early interleaving. Counts can use remaining questions after ordinary work ends, and refinements draw from the shared total. A question already asked is always charged.

Within a level each live prefix gets a share while slots remain. [Route order](../../Fox/Migration/Paths.lean) favours changed refusal reasons, work ports and reversibility flags. When a share is small, the search can inspect up to 16 alternatives for an immediate difference before filling it. None of these syntactic cues establishes a loss. A changed amount on the same work port can matter just as much. For 128 roots, one question each exhausts the entire initial reserve.

The comparison used the executables at `407b831` and `5dfeef1` on the same inputs with the same limits. The driver constructs the complete input streams independently, including reversible stacks. It runs both packed editions even when the earlier search missed. The following counts are questions, including failed guesses. A dash means no witness within 512 questions.

| Saved case or search pressure | Earlier | Revised | Concrete calls |
| --- | ---: | ---: | ---: |
| 7,785 at the deadline, one root | 361 | 361 | 13 |
| Last of 8 distinct roots | 491 | 396 | 13 |
| First or last of 20 | 512 | 449 | 13 |
| Last of 64, acceptance declared first or last | — | 387 | 13 |
| Last of 80 | — | 451 | 13 |
| Last of 128 | — | 512 | 13 |
| 24 extra ports, acceptance last, reversible | — | 501 | 13 |
| 24 extra ports, acceptance last, irreversible | — | 506 | 351 |
| Two payment rates, start at 7,840 | — | 83 | 48 |
| Two payment rates, start at 8,768 | — | 83 | 512 |

Of 31 reviews, 14 produced a witness on both builds and another 12 produced one on the revised build. Four of the gains concern roster size or order, six concern extra ports with acceptance last, and two require different payment rates. The five remaining reviews have distinct explanations.

* In two reviews with 32 extra ports, the source checker could not establish reachability of the manual branch. Neither build reached migration search. Check `diagnostics` for `coverage`.
* In one review payment is forbidden at 7,790. In another the saved age is already 300,001 ms. Neither supplies the proposed history. Both remain inconclusive.
* Starting at 8,770, both packed policies confirm a genuine difference on call 513. Neither search can report it within the expansion limit.

Two [injected failures](../../tests/ProofTests/Preimages.lean) exercise different boundaries. A missing or malformed solver reply sets `solverFailed` before any replay. A satisfiable assignment refused by the verifier increments `replayDeclined` while `solverFailed` remains false. Neither can yield a witness. In the separate [ordinary depth controls](../../runtime/tests/preimages.py), an early prototype interrupted ordinary work after 128 questions and used a count for the eight-call witness. The revised threshold keeps both the five- and eight-call examples ordinary. A ninth call still needs a count.

### Two adjacent runs

Let the balance be 7,840. A payment removes two units above 7,800 and one unit thereafter. Acceptance differs at 7,773. Solving only for the final balance permits many answers to $2k+h=67$. The two guards must also hold throughout their respective runs. They force $k=20$ and $h=27$. A refusal at 7,790 passes both endpoint tests but invalidates the second run at index ten.

[The pair search](../../Fox/Migration/RunPair.lean) uses two adjacent slots for irreversible translations with distinct increments. Both keep the stage clock running. The original comparison allows consecutive calls at one age. The second begins in the mapped records after the first. Each slot fixes its own payload. The final step can expose a direct difference, such as a commitment against a refusal, or a conditional difference during expiry. Both counts, earlier inputs and the final payload share one assignment. `intervals` applies the single-run lemma twice. Expanding the later slot first preserves the indices of earlier payloads. `expanded_length` bounds the resulting word, including its ordinary prefix and final observation. A separate expiry control puts all 47 payments at 300,000 ms, then changes the work requested by the wake at 300,001 ms. The two packed editions issue different escalation rounds.

At each eligible level the search considers up to eight first runs, eight continuations per run and 32 final trials per continuation. At most 32 of the 512 questions go to pairs. Pair proposals get one checked assignment each. The single-run shortening and refinement procedure does not apply to pairs. A missed model, separated runs, two reversible runs or a highly branching prefix can still defeat the search.

### Search limits and possible regressions

* The search uses eight slots, up to 512 expanded calls and at most 64 repetitions inside a reversible run. The separate budget for concrete attempts is 512, including direct samples. Conditions and saved field expressions use the 4,096-node history limit. No byte or wall-clock bound follows from these counts.
* Giving one path a question can displace another. Neither the order nor a shortest explanation is guaranteed. Shared payloads within a run cannot describe arbitrary changes of input. The gap below is common to the case, so a separate rate for each port needs a different assumption.
* These measurements concern wide live record conversions. The default differential search, linked flows, journals and source coverage have their own bounds. No failed search establishes agreement.

### How much time can a run consume?

An office has 10 ms left. It needs ten payments followed by acceptance. With a 1 ms gap, the payments can arrive at offsets 0 through 9 and acceptance at 10. A clerk with only 9 ms can finish the payments but cannot submit that timely acceptance. With 8 ms even the payments no longer fit. The distinction between calls and gaps matters when a counterexample is used to hold a release.

The [review input](instalments/call-gap.json) puts `callGapMs` beside `roster`. Its two natural numbers `min` and `max` specify an inclusive interval $[\ell,u]$ for **every consecutive pair of public calls** in the proposed history of a case. Setting $\ell=u$ gives a fixed delay. The first call can wait any nonnegative time after the cut. Wakes and undo count as calls. An expiry and the following message within one turn share a single arrival. Nothing in this input forces the host to deliver a message.

**An isolated run.** Suppose a stage has age $a$ and deadline $d$. For $k\ge1$ timely calls without a reset, the exact condition is

$$
a+(k-1)\ell\le d.
$$

Every admissible schedule has its last call at least this late. Delivering immediately and using each minimum gap attains the bound. [`Timing.limit_iff`](../../Fox/Migration/Timing.lean) proves both directions with the expansion cap included. A zero minimum leaves the call cap intact if the case is still timely. [Single runs](../../Fox/Migration/Accelerate.lean) use this bound while choosing counts. [Two adjacent runs](../../Fox/Migration/RunPair.lean) must also fit their combined count, since the change of rate does not reset the clock. A prefix, subsequent acceptance or expiry may impose additional constraints.

**One schedule through the whole word.** Write $t_0=0$ at the cut and require $t_1\ge0$. For subsequent calls require $\ell\le t_i-t_{i-1}\le u$. If $j$ is the last reset, the age at call $i$ is $t_i-t_j$, with the saved age added only before the first reset. A timely call requires age at most $d$. A proposed expiry requires age at least $d+1$. The search also preserves positive ages used to distinguish clock resets. At age zero a reset and an unchanged clock can look identical. Where the deadline permits, a positive representative on the same side of expiry identifies the reset for the next constraint. If only age zero is possible, both origins give the same reading.

The existing [placement solver](../../Fox/Application/Placement.lean) supplies a common assignment, a checked negative cycle, or no verdict. In a first experiment the integer constraints omitted $t_1\ge0$. With deadline 0 and saved age 1 they allowed a pre-cut delivery. The subsequent natural-time check refused to use it but could not classify the contradiction. The explicit constraint closes this gap.

[`Timing.verify`](../../Fox/Migration/Timing.lean) reconstructs the clock from the exact delays and each actual reply. It checks the side of expiry at every step. `Evidence.complete` shows that pairing delays and events drops neither the last call nor any earlier input. `Evidence.sound` ties the actual gaps and saved-age execution to [`Distinguish.refutes`](../../Fox/Migration/Distinguish.lean). A [separate replay](../../Fox/CLI/LiveLayout.lean) rebuilds the public requests for both policies. The direct samples and finite layout comparisons also respect the supplied gaps. All reported witnesses must replay. The following results connect the clock constraints and the returned JSON objects to this typed check.

**A reset can make the upper bound decisive.** Filing starts a fresh 10 ms deadline. Seven payments must precede an expired wake. With exactly 1 ms between deliveries the wake is only 8 ms after filing, regardless of how long the clerk waited before filing. Allowing 1 to 2 ms gives the observed gaps $1,1,1,1,1,2,2,2$. Payment seven arrives at 9 ms and the wake at 11 ms. Moving only the last call fails because it would need too large a gap. For a clock already running at the cut, the first wait can matter. At age 299,980 ms a wait of 11 ms followed by ten unit gaps puts the tenth payment at 300,000 ms and the wake at 300,001 ms.

**Checks.** The [Lean grid](../../tests/ProofTests/Timing.lean) uses deadlines 0 through 5, all ten gap intervals with endpoints between 0 and 3, six payment lengths, two final observations and eight starts. Seven starts use saved ages 0 through 6. The eighth resets the clock by filing from an initial age of $10^{60}$. Direct enumeration of permitted gaps and the checked placement agree on all 5,760 cases, including 2,304 fixed-gap cases. There are 1,754 replayed differences and 4,006 inconsistent clock systems. The test rejects an unknown verdict, even when enumeration finds no schedule.

The [public tests](../../runtime/tests/gaps.py) run both packed policies and reconstruct each request using the preceding reply. These are selected examples from the checks.

| Initial condition | Gap in ms | Final observation |
| --- | ---: | --- |
| Ten payments, age 299,990 | 1 | Acceptance differs at 300,000 ms |
| Ten payments, age 299,991 | 1 | Proposed acceptance is too late |
| Ten payments, age 299,992 | 0 | All eleven calls fit at the same age |
| Twenty double and 27 single payments, age 299,953 | 1 | Acceptance differs at 300,000 ms |
| Same rates, age 299,954 | 1 | Timely acceptance fails to fit. In the changed escalation example the wake differs at 300,001 ms |
| Undo restores a balance of 7,785 at age 299,987 | 1 | Undo keeps the stage age. Twelve payments and acceptance fit |
| 511 payments, age 299,489 | 1 | Call 512 differs at 300,000 ms |

Without `callGapMs`, the 12 comparison fixtures returned identical JSON values on the revised build and `a043f23`. Adding the gap preserved seven witnesses and ruled out four previously returned histories. One overdue case remained inconclusive. `noSchedule` counts proposed clock systems proved inconsistent. `clockUnknown` records failures to establish a clock verdict. `replayDeclined` counts failures of concrete verification. The counters concern attempted symbolic proposals, excluding counts pruned before replay. A missed history supplies no permission to replace any case. The gap does not enter the proof of preservation, the independent roster check or the snapshots issued to the host.

### Does the printed history match the checked path?

A permit office receives a filing for 7,777 units and then an acceptance request. Round one puts the new record in `Initial`, round two in `Appeal`. The old policy accepts both. The new one refuses both with `Manual`. Checking only the last answer would let an appeal stand in for the initial filing. The [test](../../tests/ProofTests/LiveTrace.lean) changes the first payload while keeping the two delays and the refusal fixed. Each history replays separately. Neither can stand in for the other.

Even comparing **all replies** can miss a timing change. Start in `fresh` at age 17 ms and file after 3 ms. Repeat at saved age 18 ms. The two requests have ages 20 and 21 ms respectively. Filing starts a new stage in each run, so both replies carry age zero. An acceptance 1 ms later gives the same second reply in both runs. The checker accepts each history at its own root and declines a replay that starts the two editions at different ages.

**Clock constraints.** Fix the old machine, the entire saved frame including undo, its age, and a word of events with representative ages. For each event, preserve the side of expiry and require a positive age if the representative is positive. Positivity distinguishes a clock reset from a same-stage commit. A zero representative permits both zero and positive readings on the same side of expiry.

Write $t_i$ for nonnegative integer delivery times and $t_0$ for the cut. The [definition `Fits`](../../Fox/Migration/Timing/Constraints.lean) checks that the times are nondecreasing. After the first delivery it checks both gap bounds. Each call adds $t_i-t_{i-1}$ to the age returned by the preceding turn. This definition uses the actual machine, without the constraint builder's clock origins.

For every matrix $Z$ successfully built for that word, `constraints_iff` proves

$$
t \models Z \quad\Longleftrightarrow\quad \mathrm{Fits}(t).
$$

The induction relates the previous age to $t_k-t_j$ plus the initial age carried by the current origin $j$. For one step `window_iff` reads the bounds. A positive probe on the chosen side of expiry determines the next frame and whether the clock resets. If the deadline is zero and the call timely, every permitted reading is zero. Then the next age is zero either way. This is the exceptional case in `probe_call`. With the new origin the induction applies to the remaining deliveries.

The builder itself can fail. For example, an undo on a machine without undo has no turn to probe. Could the builder lose a real execution this way? `compile_iff` proves that every timeline satisfying `Fits` produces a matrix that accepts it. The key step is that an actual call and the probe reach the same successor frame. This also covers a reset whose returned age happens to be zero.

It follows that `propose_sound` gives an actual timeline starting at zero. Conversely `noSchedule` excludes every timeline for this word and its required clock readings. The CLI counts failure to construct a turn under `replayDeclined`, separately from inconsistent inequalities. An unknown solver result or an unsuccessful second-policy replay settles no general timing question. This exclusion is narrower than failure of `Timing.verify`. A separately supplied replay can still distinguish the policies at age zero if their reasons differ. For a clock reset alone, zero hides the difference from a same-stage commit. The [timing test](../../tests/ProofTests/Timing.lean) checks both ages. No result asserts that the search considered all possible words.

**Requests and replies.** [Replay](../../Fox/CLI/LiveTrace.lean) starts at the saved frame and its proposed image. Each request must decode to the expected frame, an exact age and a common event. For matching turns the next pair of requests is built from the two actual replies. The first different mapped turn or deadline ends this comparison. An initial deadline difference has zero calls.

[`schedule_sound`](../../Fox/CLI/LiveTrace/Proof.lean) starts with a successful return from the function used for a timed proposal. Assume both machines are the reference runtimes of their programs. The theorem supplies a feasible timeline and an `Exact` witness. Reading the reported `beforeRequest` and `afterRequest` values back with their respective decoders recovers the **same complete list** of (gap, age, event) triples. The two `Reply` values of each row are those returned by the corresponding prepared decisions. A proof of `Fox.Correct` for a program additionally gives `Answers.conforms`, which connects each such decision to the source turn relation. The comparison refutes preservation at the supplied root.

This result uses strict equality of typed records, including field order. An injected noncanonical record with the fields in reverse order still distinguishes the machines. Encoding it as an object and reading it back restores schema order. The checker declines that proposal. It also declines an extra wake after a genuine disagreement. The shorter prefix would refute preservation, but would leave one proposed delivery unaccounted for. Direct samples and paths without a supplied range share the checked replay. They have no claim about an externally supplied schedule.

**Independent checks.** On 75,000 fixed placements, direct arithmetic and the emitted inequalities agreed. There were 879 feasible placements. The grid includes tied and backwards times, a zero deadline, a reset on filing and a same-stage payment. On 12 example populations with and without a gap, the 24 parsed reports agreed with `ef58c64`. Eighteen contained witnesses. Running the 766 requests in those witnesses through separately packed policies reproduced all 766 replies.

The proof concerns parsed request and reply objects for the specified programs and map. It makes no claim that arbitrary bytes survive transport, that a source file was faithfully parsed, that the supplied map expresses the intended conversion, or that a host installed or ran the named programs. The [public tests](../../runtime/tests/gaps.py) exercise packing and line transport separately.

### Which rule produced the saved record?

A budget has a limit of four. It has used three units and can undo twice, first to one unit used, then to zero. The [new representation](allocation/map.fox) stores the remaining allowance. A proposal must therefore store one now and three and four in that order on the stack. If two clauses both convert zero to four, both the new decoder and an inverse can succeed. Yet the last undo has two applicable clauses.

Four checks connect the supplied row to its replacement.

1. [Reading a row](../../Fox/CLI/LiveFrames.lean) links its ID and saved object to the decoded frame, key table and age. Rebuilding each record from the declared fields and its own assignment must reproduce the decoded record. This check also requires the state bounds and invariant. It concerns typed field order. The order of object members in JSON is immaterial.
2. [`Decoded.Method.sound`](../../Fox/Migration/Decoded.lean) gives exactly one result per record and recovers the ordered frame. The finite proof needs membership in its verified table domain. A template needs agreement with the actual selection. Guarded and partition proofs use the decoded assignment to establish their domain premises. For a state with clauses, [`Converted.origin`](../../Fox/CLI/LiveFrames.lean) traces the sole enabled occurrence to a clause in the parsed map. The initial `fresh` state and states without clauses use identity.
3. Given successful loading, roster installation in the model and complete reissue, `LiveLayout.converted` proves that every replacement reloads under the target policy at the same age and keys. The function that maps the current record and the entire stack is also the one used in the proof of future agreement over the admitted inputs.
4. [`replacement_exact`](../../Fox/CLI/LiveFrames/Proof.lean) reads the JSON object produced by `LiveReview.replacementRows`. It recovers the exact list of case IDs and saved objects, in order. `Reissue.traversed` gives the order of the current rows, which can differ from roster order.

The [tests](../../tests/ProofTests/Decoded.lean) distinguish equal outputs from unique selection, including an identity fallback on a finite table miss. The [executable checks](../../runtime/tests/live_layout.py) exercise two consecutive undos and refuse the whole batch for a gap or overlap at zero in either roster order. A larger control reverses the rows of 1,000 cases. It checks all 2,571 record positions against the expected values, including repeated histories with distinct IDs. A single invalid amount in the fourth undo entry of the last case blocks the batch.

These results assume the parsed programs and the migration binder. They do not prove the byte parser, the complete CLI control flow, the origin or freshness of the roster, or the host's publication step. The [timed counterexample](#does-the-printed-history-match-the-checked-path) has a different purpose. A rejected proposal may have no valid conversion proof.

### What does an eligible review establish?

Case B is inspected first. Case A fails on its second undo. Suppose the inspector for A includes `"status": "eligible"` and a replacement in its diagnostic object. Has the caller received a proposal? [The gate](../../Fox/CLI/LiveReview/Gate.lean) accepts only a stop or evidence about the root it asked the inspector to examine. [`Verdict.stopped`](../../Fox/CLI/LiveReview/Proof.lean) proves that a stop cannot print that status and cannot supply a replacement. This holds even with entitlement, timing and guarded conversion details present.

Read `status` from the command's JSON object before serialisation. For an eligible review, `Verdict.eligible` recovers the offer whose roster, checks, expected edition and replacement appear in that object. The exit code is zero and `installed` is false. For ordinary, linked and journal reviews without a map, `LiveReview.eligible` also recovers the request and a successful run of the review on those inputs. `Passed.roster` gives the common records of the two exports, evidence for each root, a later edition and the exact result of the replacement function. If a certificate is requested, `certificate_eligible` identifies its snapshot and replacement separately. These statements concern the checking path. Each protocol has its own theorem about the evidence the inspector supplies.

For a map, [`LiveLayout.eligible`](../../Fox/CLI/LiveLayout/Proof.lean) starts at the same status field. It derives the successful reads, roster check and reissue required [above](#which-rule-produced-the-saved-record). Both exports supply the same row for each ID. The replacement covers precisely those IDs in current export order. Each saved object reloads under the target policy with the mapped frame, age and keys. An explicit conversion also has a unique selection and an inverse on every current and undo record. For a rename, the theorem gives the mapped frame and future agreement. It does not derive a clause of the conversion language for a rename.

The future agreement cannot be restricted to a convenient sample. [`alphabet_covers`](../../Fox/CLI/Diff/Exact.lean) connects a successful enumeration to [`Ordinary.covered`](../../Fox/Equivalence/Alphabet.lean) for every valid payload on an external port. `Inputs.wake` and `Inputs.undo` cover wakes and enabled undos. When enumeration fails, an approval must cover all events. [`FrameMap.continuation`](../../Fox/Migration/FrameMap.lean) extends the agreement to arbitrary finite sequences of admitted calls. The diagnostic `callGapMs` cannot weaken this claim.

The [tests](../../tests/ProofTests/Approval.lean) inject the false approval above and a failed final save. The [command test](../../runtime/tests/live_layout.py) changes just the second undo entry, preserving the visible record. Review with and without the independent source withholds the proposal. Lean checks the command object of a typed review. File selection, I/O, byte serialisation, the truth of the export and atomic publication remain outside this result. A JSON object received from elsewhere carries no such guarantee on its own.

### Can the caller send the same event after migration?

The [pricing example](../../docs/examples/rates/before.fox) stores `Regular` as zero and `Express` as one. Reversing the declaration keeps the integer bounds but makes the same label decode to a different integer. Moving the declaration down two lines changes neither label. The [executable comparison](../../Fox/CLI/Decision.lean) retains the compiled domains, choice labels in order, decimal bounds with their spelling, event schemas and undo capability. It ignores source line numbers. Equality is a sufficient condition for two decoders to agree. Comparing whole domain tables can reject differences in unused declarations too.

**Reading a public message.** [`Codec.read_iff`](../../Fox/Recorded/Fields/Proof.lean) characterises success for a parsed fields object. Its size must equal the number of declarations. Each declared name must occur, its scalar must decode under the declared type and the resulting integer must satisfy its bounds. The typed record follows declaration order. `Codec.reordered` transfers a successful read to an object with the same size and member lookups, regardless of how its tree was built. These are statements about parsed objects. They do not decide how a JSON parser handles duplicate names in the input text.

In the [signing process](../../tests/cases/signing.fox) only a second person can mark a request as large. At a total of 150, changing the final `A` in the signer’s key to `a` can change the outcome. `Codec.key_identity` proves that two accepted strings have the same encoded value exactly when the strings are equal. `Codec.read_key` follows a named key through the typed record and the lookup used to recover its spelling. [`Decoded.faithful`](../../Fox/CLI/Decision/Proof.lean) includes keys introduced by the current record, the undo stack and the new event. Repeated occurrences agree.

**The next call.** Take an eligible ordinary review with a map. For each supplied ID, [`eligible_calls`](../../Fox/CLI/LiveLayout/Public.lean) finds the existing row in `current` and the corresponding row in the printed replacement. Form two requests from their respective states, fields and stacks. Give both the same exact age and any JSON event. The theorem covers both outcomes.

* If the event fails to decode, both prepared policies return the same error.
* Otherwise the decoders produce the same event and key table. If the old machine produces a turn, the new machine maps its committed states, final frame and undo stack while preserving the ordered work, refusal reasons and entry time. If there is no turn, neither side has one. A disabled undo is such a case. The runtime checks that permission after validating the clock.

The conclusion identifies each result of `Portable.Policy.decide` with its own call to the renderer, including when explanations are requested. The next section follows the saved frame through repeated calls without explanations. The [continuation result](#what-does-an-eligible-review-establish) concerns arbitrarily many typed calls. For a single correct program, `packed_conforms` also recovers the allowed source turn and the existing interval guarantee from a successful decision. The paired theorem uses an exact age. Neither result verifies which bundle a host loaded or how it measured the age.

The [tests](../../runtime/tests/decoder.py) vary field order, scale, choice labels and key spelling. They resume a signed case with undo and both permit rounds immediately before, at and after expiry. A request for disabled undo with an interval spanning the deadline must still report the ambiguous interval. Checking undo permission during field decoding would lose that diagnostic.

A comparison with `00e025a` covered 1,321 calls through five packed policies. All 884 successful replies and 435 error replies matched. The remaining two requests had multiple defects. Both editions rejected them, but the new reader reported the missing choice before the malformed decimal and the malformed stack before the unknown state. The proof does not prescribe which error an earlier version of the decoder would have reported.

### Which parts of a reply can be used again?

A permit expires after 300,000 ms. At 300,001 ms the office tries to accept it. The [first answer](permits/before.fox) commits `Done` and sends `Clerk.Escalate`. The second refuses the event with `Closed`. A caller that discards the reply on seeing `reject` loses both the escalation and the clock reset.

**Printing.** [`render_iff`](../../Fox/CLI/Decision/Reply.lean) gives necessary and sufficient conditions for ordinary rendering without explanations. Every stored or committed record and every work request must have a known tag and known fields. Each key field must have a spelling in the key table. [`Printed`](../../Fox/CLI/Decision/Reply.lean) relates the final decision and reason to the last answer. The arrays `answers` and `requests` contain the encoded rows and all the encoded work in order, even after a refusal. The clock uses the final frame and the turn's entry time. A successful explanation leaves those observations unchanged.

**Reloading.** Printing alone allows lossy records. The [counterexamples](../../tests/ProofTests/Reply.lean) give key A the spelling of key B and put the integer 2 in a Boolean field. Both print. Neither decodes to the original record. These are deliberately malformed internal values. [`Restorable`](../../Fox/CLI/Decision/Fields.lean) requires distinct declared names, numeric fields in declaration order, domain membership, reversible scalar representations and the state invariant. The [scalar proofs](../../Fox/CLI/Decision/Scalars.lean) cover unformatted whole numbers, Booleans, keys with their accepted spellings, in-range choices with distinct labels and nonnegative fixed-point amounts with a positive declared scale. In particular, `0.01` and `100.00` both retain their two decimal places. [`Ready.save`](../../Fox/CLI/Decision/Reply.lean) applies this to the current record and every undo entry, with undo enabled for a nonempty stack. Reload recovers the exact typed frame. The key table may shrink because a key found only in the event is no longer needed.

**From a verified policy.** [`Implements.ordinary`](../../Fox/Portable/DecisionProof.lean) starts with the certificate for the parsed trees and a successful comparison of the packed bytes with the snapshot. For a decoded request and any allowed source turn, [`Checked.decide`](../../Fox/CLI/Decision/Reusable.lean) produces a successful ordinary reply without explanations. Its `Printed` conclusion includes the exact frame after reload. There is no assumption that the caller can print or reload any of the results.

Preparation [checks the layout](../../Fox/CLI/Decision.lean) once. A Boolean with bounds 0 to 2, a choice with the wrong number of labels or a decimal with different scaled bounds would invalidate the argument. The layout check requires distinct field names within each state and each outgoing work record. Invariants must use the fields of the state they describe. Neither the empty type name nor the millisecond literal marker `ms` may denote a key. The internal `after` event stays private, and reversible routes require undo support. The check concerns the supplied declarations. Swapping two choice labels preserves their bounds and changes the meaning of the policy. Comparing input signatures still matters across policies.

A letter sent to B by owner A illustrates why the proof keeps the keys from the entire request. The final state `Sent` can forget both identities. [The typed action](../../Fox/CLI/Decision/Provenance.lean) can still print the letter's recipient. A key expression must read an input field or choose between typed expressions, so the accepted spelling is available before the next request discards it. The [test](../../tests/ProofTests/Reply.lean) checks both the work and the empty table after reload.

**Continuing after migration.** For two verified reports and an eligible ordinary review with a map, [`eligible_replay`](../../Fox/CLI/LiveLayout/Continuation.lean) pairs the current export with the printed replacement for every supplied ID. It uses the same map for the whole roster. Verification here means that each snapshot compiled to the program in its report and that the program is correct. `Verified.ofCertificate` recovers correctness from the certificate's parsed trees, binding and verification proofs, given that compilation link. A report assembled independently of the snapshot cannot establish it by its name alone.

Take any finite sequence of elapsed times and JSON events. Each side reads its own `state`, `fields`, `stack` and `ageMs` and adds the next gap to that age. [`Related.step`](../../Fox/CLI/LiveLayout/Resume.lean) now derives printable replies and related saved frames from the two policies. A refusal after expiry keeps the earlier work and uses the returned age, so calls can continue. A malformed event or a missing turn stops both replays with the same error. The conclusion applies to every prefix. The [executable test](../../runtime/tests/resubmit.py) follows both policies across expiry.

The theorems concern Lean JSON values. They assume the supplied frame and event describe the intended case. Byte transport, elapsed time measurements and delivery of the work remain with the host. An interval reply reports the updated range and remaining delay. The repeated-call result uses exact ages. In particular a range returned after entering an untimed state cannot be supplied as `ageRangeMs` on the next request.

### Why these techniques

[Under-approximating loops in C programs](https://www.kroening.com/papers/fmsd2015.pdf#page=6) combines closed forms with a universally quantified intermediate test. Certain monotone guards allow endpoint elimination. The blocked payment is a counterexample to doing that for every guard. [Frohn's modular calculus](https://arxiv.org/pdf/2001.01516) motivates classifying individual conjuncts. A next optimisation can prove which conjuncts are monotone and keep explicit checks for the rest. [Counterexample-guided refinement](https://cse.usf.edu/~haozheng/lib/verification/abstraction/cegar-smc.pdf) motivates learning from the concrete failure. Here each added constraint concerns two positions of one selected run. No global abstraction of the process is inferred.

[Trace automata](https://arxiv.org/pdf/1410.5764) can exclude redundant executions when coverage is justified. [CBMC's unwinding assertions](https://model-checking.github.io/cbmc-training/faq/loop-unwinding.html) illustrate the extra obligation needed to conclude safety after bounded exploration. Neither justification follows from our budget. [KestRel](https://arxiv.org/pdf/2404.08106) aligns computations with different internal structures. That could help when one edition uses two internal operations for one decision. Public refusals, requests, deadlines and undo positions must still match at the contract boundary. Collapsing externally visible calls is unsafe even when their net balance is equal.

## A proof beyond the count limit

A club promises that the new cumulative credit will never fall below the old one after migration. The old rule pays 50 on validation and 50 on a claim. A claim returns the member to pending, so the cycle can repeat. The candidate pays $x$ and then 10. Either validation or expiry can issue the first credit. An overdue claim can issue **both credits in one turn**. Check the promise after each request.

| First new credit | Surplus changes | Before (`b93d126`) | With checked bounds |
| ---: | --- | --- | --- |
| 89 | +39, −40 | Retained | Retained, 99 against 100 |
| 90 | +40, −40 | Inconclusive at 512 states | Eligible, two frames per member |
| 92 | +42, −40 | Inconclusive at 512 states | Eligible, two frames per member |
| 92, first member active | −40 first | Retained | Retained, 10 against 50 |

The earlier check could keep 32 units of favourable surplus, too little to pay the subsequent cost of 40. Replaying the apparent loss with exact sums prevented a false alarm. Exact closure then carried two unbounded totals, even on the net-zero cycle. Increasing 32 would transfer the same problem to another policy.

### A certificate per vertex

Assume a graph with one edge for each matched credit. Preserve order inside turns, represent intervening steps, and include all facts affecting future choices in a vertex. Let an edge have weight $w=b-a$ for replacement of $a$ by $b$. A certificate assigns a nonnegative integer $p(s)$ to each vertex in a successor-closed set containing the starting vertex $r$. Require $p(r)=0$ and $p(t)\le p(s)+w$ on every edge $s\to t$ in that set.

[`exact_criterion`](Potential.lean) proves necessity and sufficiency for every finite walk to keep nonnegative surplus. Necessity takes the least reachable surplus at each vertex. Sufficiency sums the inequalities. [`every_credit`](Potential.lean) connects an arbitrary walk to the production definition of a running floor via [`Entitlement.prefixes`](../../Fox/Migration/Entitlement/Balance.lean). The certificate 0 at pending and 40 at active works for both safe cycles. For the 92 case 40 is a sufficient lower bound, even though the least reachable active surplus from pending is 42.

This is the universal-path special case of a weighted safety problem. [Energy games](https://arxiv.org/pdf/2307.08442) also allow a player to choose moves. A migration reviewer cannot choose which legal customer input arrives. A finite graph permits shortest-path search. A reachable negative cycle eventually loses any finite credit. A negative path without a cycle already disproves the zero-credit guarantee. [CSLib Frontier's Bellman–Ford results](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/BellmanFord/Basic.html) cover signed weights, shortest distances and reachable negative cycles. Those theorems are candidates for reuse. Verifying a proposed vector of inequalities needs no trusted shortest-path implementation.

### From a saved case to a proof

The [live check](../../Fox/CLI/LiveReview.lean) first tries a table of bounds for **one** clause of the form `per case always next.points >= prior`. Each row describes a saved frame including its fields and undo stack. Every member starts with zero surplus, whatever the stage at the cut. No earlier payment can fund a later loss.

1. [Discover frames](../../Fox/Migration/Entitlement/Potential.lean) by running both editions on the same input and representative age. `Entitlement.next` compares the resulting frames, answer boundaries, refusals and ordered work under the declared exception. For a turn from $s$ to $t$, let $d_i$ be the sum of its first $i$ credit changes. Include $d_0=0$. Let $D$ be its final change and $m$ its least $d_i$.
2. Propose natural bounds with $p(r)=0$, $p(t)-p(s)\le D$ and $0-p(s)\le m$. The first inequality carries the obligation across a silent turn too. The second pays for every intermediate loss, even when the turn ends ahead. These are difference constraints, so [the existing clock solver](../../Fox/Application/Placement.lean) can supply the numbers.
3. [Check the table](../../Fox/Migration/Entitlement/Potential.lean) against both machines again. The initial row must cover the empty balance. Every move must lead to a covered successor. [`account_totals`](../../Fox/Migration/Entitlement/Accounting.lean) checks each credit in order before weakening the resulting surplus to the next bound. The proof uses no assumption about the completeness of discovery or the correctness of the proposed inequalities.
4. [`allAges`](../../Fox/Migration/Entitlement.lean) transports the checked decisions to every natural elapsed age using the common deadline. `Potential.sound` gives paired runs on every finite continuation over the supplied event alphabet. `Honours.floor` reads both streams independently and gives equal lengths and the prefix inequality for each index. [`Review.entitlements`](../../Fox/Migration/Review.lean) applies the continuation guarantee at each reviewed root. Before exploring continuations, the [gate](../../Fox/CLI/LiveReview/Gate.lean) checks roster membership and requires the reviewed and current batches to agree on policy identity and saved values. The command also checks that every clause can apply before returning one read-only proposal.

The [replay](entitlements/cycles.py) checks 216 packed replies per build across three tiers, two stages, three ages, three inputs and four policies. Both safe candidates now pass with 18 representative moves per member and `maxCreditBound` of 40. The bound is the largest lower bound in the table. The member who enters active with 42 still owns the other two points. Placing an already active member last, after two successful checks, still withholds the full proposal. A pending case already past expiry can receive both credits in one turn.

An unsuccessful search for a table is inconclusive on its own. The command can still try a capped summary and exact totals. A refusal to migrate on the grounds of a loss requires a concrete replay. Ceilings, multiple clauses, group promises and other predicates retain their existing checks. The theorem concerns typed models and their declared events. It cannot certify the input files, the completeness of the supplied roster, installation or payments by a provider.

### Can one credit finance several claims?

In [a second experiment](entitlements/debits.py), validation pays an extra $40n+3$. Each of the next $n$ claims costs 40 relative to the old policy. The last claim returns the member to pending. For a negative control reduce the extra payment to $40n-1$.

| Claims per cycle | Frames per member | Moves | Largest lower bound | First loss in control |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 18 | 80 | Credit 3 |
| 8 | 9 | 54 | 320 | Credit 9 |
| 24 | 25 | 150 | 960 | Credit 25 |

All three positive cases permit a full replacement. Each control loses exactly one point.

### When can review explain a late loss?

Give the member 1,000 extra points once and let each claim cost one point forever. The 1,001st credit brings the totals to 50,050 each. At credit 1,002 they are 50,100 and 50,099. Direct replay of both packed policies establishes this loss. The previous command (`29f1d92`) stopped at 512 saved states. The development build now returns the complete history and withholds the whole proposal.

**Why the clock matters.** A proof of safety can check a larger set of ages than a particular member can still reach. That larger set cannot justify a counterexample. In [the timed experiment](entitlements/late.py), validation must happen by 1,000 ms. It gives the member 600 extra points. Each expiry costs three points against the old policy. A claim restores two and starts the next period. An expiry and its claim can occur in a single turn.

| Saved age | First input | Later inputs | Live result |
| ---: | --- | --- | --- |
| 1,000 ms | Validate immediately | 599 claims at intervals of 11 ms | Retained on credit 1,198 |
| 1,001 ms | Expiry closes the case before validation | The cycle cannot be entered | Inconclusive, no witness |

After 598 claims the member is two points ahead. The next expiry brings the totals to 59,900 and 59,899. The same turn ends at 59,950 and 59,951. Comparing only the final reply totals would miss the loss. [The experiment](entitlements/late.py) constructs every request independently, runs both packed editions and checks all 1,199 credit comparisons. An expired case remains unresolved because the universal proof still considers the earlier age.

**Finding a schedule.** After the ordinary checks are inconclusive, [cycle search](../../Fox/Migration/Entitlement/Cycle.lean) starts at the member’s actual frame, undo stack and elapsed age. It tries each admitted input immediately and, where possible, at the first overdue millisecond. [`Overdue.step`](../../Fox/Equivalence/Overdue.lean) adds a nonnegative delay and subtracts the time of the last stage change. A repeated vertex must restore the age as well as the entire frame. Both editions must produce compatible turns. Each edge stores its delay, event, net change and lowest intermediate change. The graph admits at most 512 timed vertices and 32,768 attempted moves.

[The clock tests](../../tests/ProofTests/Loss.lean) vary four entry deadlines, seven starting ages, four periods and three initial gains. All 336 combinations agree with the arithmetic of the example, including period zero and ages of $10^{30}$ ms. In the live cases the planned waits are one millisecond beyond the period. Shortening each such wait by one millisecond prevents expiry on the first attempt and removes the loss from that history. A refused attempt can still leave elapsed time on the clock.

At a fixed call depth, compare arrivals at the same timed vertex. For a turn with net gain $D$ and least prefix gain $m$, test $s+m<0$ before propagating $s+D$. Even a profitable self-loop can lose on its first credit. A smaller surplus reached within the same number of calls leaves every losing continuation available. The [Lean proof](../../Fox/Migration/Entitlement/Potential.lean) composes batches with `changes_append` and proves this implication for a common suffix in `lower_surplus`. Reusing the same suffix requires equal records, stack and elapsed age. The arithmetic alone cannot supply such a schedule.

The algorithm reads a frozen layer and stores improvements for the next one. This keeps a cheap, longer route from suppressing an earlier arrival before its successors have been examined. After 262,144 edge visits, the fallback tries a single negative cycle from [the difference solver](../../Fox/Application/Placement.lean). It uses the least net gain among parallel edges on that route. Both methods have the same expansion and replay limits. `witness.pathSearch` records the visit count and the fallback flag.

**Checking the answer.** [`Loss.sound`](../../Fox/Migration/Entitlement/Loss.lean) concerns a particular sequence of delays and admitted events. Both runs must exist from the supplied case. The checker reads the two ordered streams independently. It establishes equal lengths, the two cumulative amounts at the reported position, strict loss there and the absence of an earlier loss. [`Honours.floor`](../../Fox/Migration/Entitlement.lean) then rules out compliance. The proof uses no premise about how a cycle was found. [The command](../../Fox/CLI/Entitlements.lean) also rebuilds both requests at every step. It requires the replay to fail in the final turn at that same credit and with those same totals. Only this extra search reports `witness.creditNumber`, counting from one. The ordinary witness fields keep their meanings.

**How far a witness can go.** Expansion stops at 4,096 calls, including the path to the cycle. This limit is independent of the number of credits, graph size and ordinary search budget.

| Extra points | Available cost per claim | First failing call on the indicated path | Review |
| ---: | ---: | ---: | --- |
| 4,094 | 1 | 4,096 | Retained |
| 4,095 | 1 | 4,097 | Inconclusive |
| 999,950 | 1 | 999,952 | Inconclusive |
| 5,000 | 1 or 3 | 1,668 using the larger cost | Retained in both declaration orders |

Originally the last experiment missed the loss with the one-point debit listed first. Both events leave the same timed record. Choosing the three-point debit on that hop recovers the shorter explanation. A long report includes every complete turn. The call budget alone gives no byte limit. An unresolved search returns no witness or replacement.

**Competing routes.** [The route experiment](entitlements/routes.py) gives a member 5,000 extra points for going directly to the claims desk. A referral, followed by enrolment, gives just 600. Every claim costs one point. The direct path would take 5,002 calls to lose. The referral takes 603, with the first deficit at credit 602 because referral itself is silent. Both packed policies reproduce totals of 30,100 and 30,099.

The desk can be shared or separate. In both declaration orders the single-cycle method at `407b831` missed both versions. Comparing routes recovered all four. With one desk the search made 605 edge visits and each complete JSON reply occupied 703,744 bytes in this run. With two desks the figures were 1,206 visits and 714,575 bytes. These measurements concern this fixture. Even an earliest failure on the returned history need not be a globally shortest explanation.

### How often does a small bound discard a proof?

The [two-vertex sweep](entitlements/surplus.py) assigns each of four possible directed edges either no edge or one of −40, −20, 0, 20 and 40. Trying both roots gives 2,592 rooted graphs. Two independent procedures enumerate candidate lower bounds and check actual walks. They agree on all graphs. Of 768 safe graphs, 32 have a walk of at most four credits on which a clamp of 32 reports an apparent deficit. The [Lean test](../../tests/ProofTests/Potential.lean) builds two executable models for each graph and compares the proposed and checked table with direct enumeration of walks. It accepts exactly the same 768 graphs. An independent check for a self-loop at either reachable vertex or a negative round trip identifies 1,664 graphs with a reachable negative cycle. Forcing a zero visit budget exercises the cycle fallback and finds exactly those 1,664. The layered search finds all 1,824 losses, including 160 without a reachable negative cycle. Every reported history replays and its length matches direct enumeration on this grid. These are counts of abstract graphs, never an estimate of the proportion of customers affected.

| First loss | First credit | Second | Third | Fourth | None |
| --- | ---: | ---: | ---: | ---: | ---: |
| Rooted graphs | 1,440 | 248 | 96 | 40 | 768 |

Four credits suffice **only for this grid**. Any return to the root without a loss can be deleted from a shortest losing walk. A direct loss takes one credit. Otherwise the first edge to the other vertex supplies at most 40. A negative self-loop there costs at least 20 and spends the entire surplus in at most three repetitions including the losing one. A nonnegative self-loop can be deleted. In a safe graph the least surplus at the second vertex is the weight of the direct edge from the root, or that vertex is unreachable. Hence trying 0, 20, 40 and exclusion suffices. Neither finite bound is a premise of the Lean theorem.

## Which questions still need a different argument?

### Changing the representation

[Workflow inheritance](https://www.vdaalst.com/publications/p115.pdf#page=33) treats transfer rules as partial maps. A partial map is useful in analysing old and new states. Our installation contract requires an answer for the entire supplied roster. The [guarded checks](instalments/README.md) already cover persistent partitions, some guarded branches and recoverable changes. A different state with the same inverse can still start a different clock. Retain the declared forward map in every comparison.

A more permissive relation would pair multiple new records with an old one. That still leaves the choice of a particular record to install, and a relation closed under input may not allow recovery of the original record. Require a witness for initialisation, a defined recovery requirement and closure for every admitted event. A split that moves from initial review to appeal while the original stays in the same stage is a useful negative control. A positive control should require a union of safe regions that a single branch invariant misses. For nondeterministic policies specify whether the obligation concerns every allowed answer, inclusion of choices, or one approved deterministic selection. These conditions can disagree on the same pair of policies.

### Time, concurrency and children

| Question | Existing evidence | Boundary and next discriminating experiment |
| --- | --- | --- |
| Who owns the timer? | [Clock windows](../../Fox/Application/ClockWindow.lean) and [overdue comparisons](../../Fox/Equivalence/Overdue.lean) | The caller supplies ages or intervals. Vowfox computes the decision and next wake. A sleeping host can miss the whole interval. Test a host trace with a restarted timer and a delayed retry against the saved stage age. |
| Can repeated actions consume time? | [One interval between calls](#how-much-time-can-a-run-consume) covers fixed gaps, a later wake and resets. | A common gap cannot describe a payment rail limited to one submission per second and an immediate in-process acceptance. A port-specific model would have to retain the last matching arrival across intervening calls. |
| Can the reviewer infer the actual order? | [Joint schedules](observations.md) distinguish impossible, possible and necessary outcomes under the supplied observations. | Missing correlations between clocks can change the answer. Preserve shared offsets, explicit ties and predecessor evidence. Collect an independent order or report ambiguity. |
| Do local checks compose? | [Case admission](admission.md) uses exact changes in each case's contribution to a capacity. [Components](../../Fox/Equivalence/Components.lean) compare independent parts. | The [two-call check](admission.md#when-can-two-calls-change-places) preserves each caller’s observation in both orders. Three orders and two slots defeat pairwise checks made at a single snapshot. |
| Is the child guaranteed to finish? | [Pending wakes](../../Fox/Equivalence/Pending.lean) and [timed follow-ups](followup/) compare future responses on covered behaviours. | For pending wake closure, [`Pending.completion`](../../Fox/Equivalence/Pending.lean) proves eventual completion under delivery of persistently selected wakes. A tied child can still starve if the host retries the wrong wake. |

[Bengtsson and Yi](https://uppaal.org/texts/by-lncs04.pdf) explain the use of zones and difference bounds for clocks. Use them for a fixed number of clocks and explicit reset rules before proposing arbitrary deadline synthesis. [André's survey](https://arxiv.org/pdf/1907.01721) describes undecidable cases for general parametric timed automata. It gives no impossibility result for the restricted integer-age model here. [Lamport on fairness](https://lamport.azurewebsites.net/tla/book-02-02-27.pdf#page=138) distinguishes eventual service under continuous enabling from a numerical response bound. [Certifying emptiness of timed Büchi automata](https://arxiv.org/pdf/2007.04150) suggests a separate verified certificate checker for genuinely infinite behaviours. Such a checker would need a precise model of time divergence, fairness and observable calls.

### Retries, effects and saved evidence

A single public turn can contain expiry, an ordinary result and several requests. Reordering two requests, losing a duplicate or changing the identifier of an earlier receipt can have economic consequences while preserving the apparent balance. A refusal keeps the saved business frame. It cannot itself remember a failed attempt. Explicit committed attempt records, journal identifiers or a trusted input distinguish later attempts. [The journal checks](../../runtime/tests/journals.py) and [paired credit tests](paired-credits.md) cover different obligations. Neither implies that an external payment provider performed an effect exactly once.

The repeated-call proof does not compress an arbitrary stack or journal. In [visibly pushdown languages](https://www.cis.upenn.edu/~alur/Stoc04.pdf) the input controls the stack action. A public port can be reversible in only some stages, and a nonreversible commit clears the entire undo history. A candidate abstraction has to classify concrete rule effects, preserve saved fields and ages, and justify clearing separately. Try two histories with the same visible balance and different second undo frames. A summary that inspects only the top frame must fail this test.

[The portable decision interface](decision-interface.md) separates typed results, parsed requests, source evidence and the mechanics of starting a worker. For a migration, `certified` and `installed` remain false in the live reports. A source proof does not authenticate a roster, validate how a host populated a field, or force every host path to call the executable. Test integration with captured requests, deliberately swapped units, stale editions, dropped outputs and a duplicate work item. Keep database transactions, scheduling, external delivery and identity validation in the host. A second code generator, an application scanner or language-specific SDKs cannot establish any of these facts.

### Adequacy, evidence and people

The three [monograph questions](../monograph/conclusion.tex) have partial answers with explicit assumptions. The [earlier paper](uncertainty.pdf) gives a single-reading slack bound, an error trade-off for one-shot memory and a finite-family elicitation criterion. [The later note](preservation.pdf) separates choosing a reply from writing the next record. A missing ruling cannot be recovered by allocating more private memory. A client who has not decided the ruling procedure must be asked. Formal coverage of listed cases cannot demonstrate that the list is complete.

[Conformance checking over uncertain data](https://arxiv.org/pdf/2009.14452) examines bounds across possible interpretations of event data. The [purchasing replay](replay/) illustrates why one timestamp ordering need not be authoritative. [Aarts and colleagues](https://proceedings.mlr.press/v21/aarts12a/aarts12a.pdf) combine learning and testing with a reference implementation. A learnt hypothesis can supply a withheld counterexample for review. It cannot authorise the historic behaviour as a future obligation. For an agent, retain the original clause, record unresolved alternatives and derive a distinguishing question. Recheck a changed policy against a separately retained [baseline](../../Fox/Decision/Baseline.lean) so deleting both the rule and its contract does not silently resolve the dispute.

The [reader study](reader-pilot.md) remains a protocol. No reader outcomes or evidence of adoption were collected here. Measure prediction of a withheld case, confident wrong answers, time to identify the governing clause and ability to distinguish a changed permission from a changed decision. A separate demand trial would require an owner with a real pending change, a frozen answer, a comparison with their current checks and a decision to repeat the exercise. Neither synthetic graphs nor public event logs establish demand.

## Order of further work

1. **Increase assurance at the boundary of each proof.** [The next call](#can-the-caller-send-the-same-event-after-migration) now follows from an eligible mapped review. [Repeated calls](#which-parts-of-a-reply-can-be-used-again) now follow under explicit record and scalar conditions. The [replay proof](../../Fox/CLI/LiveLayout/Continuation.lean) now derives the conditions for ordinary mapped migrations from verified reports. For shared resources, check independence at the population where the calls execute. Generalising from pairs to a whole group requires a bound on every intermediate load. For snapshots and external work, document the evidence the host must supply. A proof about legal inputs cannot establish their provenance.
2. **Validate the human assumptions independently.** Use the [reader protocol](reader-pilot.md) and a frozen comparison problem. Do not rank language features by solver throughput alone. If readers miss the same condition despite correct machine results, change the expression of that condition and repeat the withheld exercise.

### Reproduce

Use the repository's pinned Lean toolchain and Z3. The controls generate temporary policies from the checked-in fixtures. No customer data or deployment access is needed.

```sh
lake build vowfox tests
v=.lake/build/bin/vowfox
d=scientific-guide/uncertainty
lake env .lake/build/bin/tests timing
lake env .lake/build/bin/tests livetrace
lake env .lake/build/bin/tests decoded
lake env .lake/build/bin/tests approval
lake env .lake/build/bin/tests decoder
python3 -B runtime/tests/decoder.py "$v"
python3 -B runtime/tests/live_layout.py "$v"
lake env .lake/build/bin/tests acceleration
lake env .lake/build/bin/tests preimages
lake env .lake/build/bin/tests potential
lake env .lake/build/bin/tests loss
python3 -B runtime/tests/gaps.py "$v"
python3 -B runtime/tests/acceleration.py "$v"
python3 -B runtime/tests/preimages.py "$v"
python3 -B runtime/tests/scheduling.py "$v" --full
python3 -B "$d/entitlements/routes.py" "$v"
lake env lean -DwarningAsError=true "$d/Potential.lean"
python3 -B "$d/entitlements/cycles.py" "$v"
python3 -B "$d/entitlements/debits.py" "$v"
python3 -B "$d/entitlements/late.py" "$v"
python3 -B "$d/entitlements/surplus.py"
```

For the scheduling comparison, run the current `scheduling.py` and `routes.py` with the executable at `407b831` and append `--baseline` to both commands. Keep `--full` for the 31 reviews.

To check the earlier results, pass the executable built at `b93d126` to `cycles.py` with `--baseline`. Use `29f1d92` with `--baseline` for `debits.py` and `late.py`. These baselines differ because the first change established safety and the second found late counterexamples.

The [counted-run tests](../../tests/ProofTests/Acceleration.lean) inspect seven successive undo frames on both sides, check the reversible cap and inject a forged huge count, a missing solver response and a verifier that declines the proposed word. The [runtime suite](../../runtime/tests/acceleration.py) checks full replies on both packed policies, including saved stages, age, pending wakes, ordered requests and undo frames. The accompanying comparison archive contains the exact inputs, both sets of reports and a replay driver for the table. The checks concern the named builds and solver, without a claim about search performance in production.
