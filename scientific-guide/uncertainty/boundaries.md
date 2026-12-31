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
| A separating word refutes continuation safety for the supplied typed models under unrestricted inputs. | [`Distinguish.refutes`](../../Fox/Migration/Distinguish.lean). The executable also requires a public replay. The theorem does not prove a JSON parser or the search strategy correct. |
| All reviewed IDs must pass before replacement. | [`LiveLayout.complete`](../../Fox/CLI/LiveLayout.lean) covers the typed installation proposal and successful reissue. The host supplies the independent roster, freshness, trusted elapsed times and atomic installation. |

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

A control with unchanged obligations and a valid state split remains `eligible`. A stale revision on a different case stops review before search. The [earlier roster test](../../runtime/tests/preimages.py) puts 513 identical cases before a distinguishing one. Repeated roots share diagnostic work. A distinct root beyond the first 512 can still be missed.

For the blocked payment, the proposed balances before the first and last payments are 7,793 and 7,774. Both pass. Payment 18 starts at 7,776 and is refused, so the proposed twentieth payment cannot reach its target. The original experiment blocked **every** path to the exception from fresh. Source reachability failed before live review. The revised control permits a fresh filing of 7,773 and starts the reviewed case at 7,793. This isolates continuation search from source coverage.

A full replay of the seven positive fixtures contained 921 calls and 1,842 packed replies. A separate input stream on the two packed policies established the 513-call counterexample. In the 351- and 512-call cases the count cost the same number of questions. Replay and report size still grow with the number of calls. Storing all intermediate stack snapshots can take quadratic space.

### Search limits and possible regressions

* Both phases share 512 symbolic questions. Once a candidate run exists, ordinary exploration can spend up to three quarters before leaving room for counts. Previously spent questions are never refunded. The earlier attempts at eight levels could consume all 512 and miss even the reversible nine-call example. Reserving room can displace an ordinary candidate. This is a trade-off in diagnosis, never an approval rule.
* The search uses eight slots, one counted run, up to 512 expanded calls and at most 64 repetitions inside a reversible run. Short ordinary prefixes and suffixes can contain the same port again. The separate budget for concrete attempts is 512, including direct samples. Conditions and saved field expressions use the 4,096-node history limit. No byte or wall-clock bound follows from these counts.
* A rule can change halfway, alternate ports, use the previous payload, or require elapsed time between calls. A single fixed translation cannot express all such runs. A word requiring two distant repetitions can exceed eight slots even if each part has a simple closed form. A result need not be shortest.
* One checked assignment does not exhaust the models of a candidate. If the typed or public replay declines the assignment the current driver can move on. Branch order, query order and resource limits can therefore change which witness is found. The search applies to wide live record conversions. The default differential search, linked flows, journals and source coverage have their own bounds.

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
4. [`allAges`](../../Fox/Migration/Entitlement.lean) transports the checked decisions to every natural elapsed age using the common deadline. `Potential.sound` gives paired runs on every finite continuation over the supplied event alphabet. `Honours.floor` reads both streams independently and gives equal lengths and the prefix inequality for each index. [`Review.entitlements`](../../Fox/Migration/Review.lean) applies the continuation guarantee at each reviewed root. The command separately checks roster identity, revisions and feasible use of every clause before returning one read-only proposal.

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

[The difference solver](../../Fox/Application/Placement.lean) can return a checked negative cycle. The search joins a path from the saved case to that cycle and repeats it until a turn dips below zero. For parallel moves with the same endpoints, the least net gain leaves the smallest surplus for the rest of the path. Switching between such moves keeps the same subsequent delays feasible. Every intermediate credit is checked again.

**Checking the answer.** [`Loss.sound`](../../Fox/Migration/Entitlement/Loss.lean) concerns a particular sequence of delays and admitted events. Both runs must exist from the supplied case. The checker reads the two ordered streams independently. It establishes equal lengths, the two cumulative amounts at the reported position, strict loss there and the absence of an earlier loss. [`Honours.floor`](../../Fox/Migration/Entitlement.lean) then rules out compliance. The proof uses no premise about how a cycle was found. [The command](../../Fox/CLI/Entitlements.lean) also rebuilds both requests at every step. It requires the replay to fail in the final turn at that same credit and with those same totals. Only this extra search reports `witness.creditNumber`, counting from one. The ordinary witness fields keep their meanings.

**How far a witness can go.** Expansion stops at 4,096 calls, including the path to the cycle. This limit is independent of the number of credits, graph size and ordinary search budget.

| Extra points | Available cost per claim | First failing call on the indicated path | Review |
| ---: | ---: | ---: | --- |
| 4,094 | 1 | 4,096 | Retained |
| 4,095 | 1 | 4,097 | Inconclusive |
| 999,950 | 1 | 999,952 | Inconclusive |
| 5,000 | 1 or 3 | 1,668 using the larger cost | Retained in both declaration orders |

Originally the last experiment missed the loss with the one-point debit listed first. Both events leave the same timed record. Choosing the three-point debit on that hop recovers the shorter explanation. Distinct routes to the cycle and separate cycles can still compete. The search tries one cycle and one route, so the first failure on the returned history need not be the shortest possible witness. A long report includes every complete turn. The call budget alone gives no byte limit. An unresolved search returns no witness or replacement.

### How often does a small bound discard a proof?

The [two-vertex sweep](entitlements/surplus.py) assigns each of four possible directed edges either no edge or one of −40, −20, 0, 20 and 40. Trying both roots gives 2,592 rooted graphs. Two independent procedures enumerate candidate lower bounds and check actual walks. They agree on all graphs. Of 768 safe graphs, 32 have a walk of at most four credits on which a clamp of 32 reports an apparent deficit. The [Lean test](../../tests/ProofTests/Potential.lean) builds two executable models for each graph and compares the proposed and checked table with direct enumeration of walks. It accepts exactly the same 768 graphs. An independent check for a self-loop at either reachable vertex or a negative round trip identifies 1,664 graphs with a reachable negative cycle. The cycle finder agrees on every graph and every returned history refutes the floor. The remaining 160 unsafe graphs have no such cycle. Ordinary search remains necessary. These are counts of abstract graphs, never an estimate of the proportion of customers affected.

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
| Can repeated actions consume time? | Counted calls preserve one age. [Scheduling](../../Fox/Application/Schedules.lean) and [placement](../../Fox/Application/Placement.lean) reason about elapsed times in observed histories. | Try ten payments requiring at least 1 ms separation with 8 ms left. A zero-delay summary would invent a trace. Add delay constraints only with a proof covering resets and the last on-time instant. |
| Can the reviewer infer the actual order? | [Joint schedules](observations.md) distinguish impossible, possible and necessary outcomes under the supplied observations. | Missing correlations between clocks can change the answer. Preserve shared offsets, explicit ties and predecessor evidence. Collect an independent order or report ambiguity. |
| Do local checks compose? | [Case admission](admission.md) uses exact changes in each case's contribution to a capacity. [Components](../../Fox/Equivalence/Components.lean) compare independent parts. | A common queue, credit pool, key or deadline can couple two otherwise separate children. Compare local proofs against a joint finite model with a tie and a second wake. |
| Is the child guaranteed to finish? | [Pending wakes](../../Fox/Equivalence/Pending.lean) and [timed follow-ups](followup/) compare future responses on covered behaviours. | A proof about finite continuations cannot force the next input. Require an explicit fairness or deadline premise and try a trace with a perpetually enabled child whose wake is never delivered. |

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

1. **Measure and improve path scheduling.** Preserve separate measurements for a genuine missed case, a redirection to source coverage, a solver failure and a concrete replay failure. Compare the current reservation with interleaved ordinary and counted paths on identical question budgets. Include several distinct roots, many irrelevant loops, a long ordinary witness and two independent runs. Admit a second count only if it preserves shared payloads, intermediate guard checks, actual delay and the expansion cap.
2. **Compare competing loss explanations.** Measure how often an affordable cycle is hidden by a more expensive route to a different vertex. Test a breadth-first prefix against one that minimises the accumulated surplus. Require concrete replay and account for the full size of a stored witness. The same timed vertex permits comparing parallel debits today.
3. **Support time-consuming loops with an explicit scope.** Start with a fixed delay per repetition, one deadline and no reset. Cross-check all starts and counts on a small discrete horizon. Widen to bounded intervals only when every returned witness has a concrete joint schedule. Add fairness only for a separately stated liveness property.
4. **Increase assurance at the boundary of each proof.** Check construction of the proposed machine and wire encoding separately from path search. For shared resources, require an independence or admission theorem before decomposing the population. For snapshots and external work, document the evidence the host must supply. A proof about legal inputs cannot establish their provenance.
5. **Validate the human assumptions independently.** Use the [reader protocol](reader-pilot.md) and a frozen comparison problem. Do not rank language features by solver throughput alone. If readers miss the same condition despite correct machine results, change the expression of that condition and repeat the withheld exercise.

### Reproduce

Use the repository's pinned Lean toolchain and Z3. The controls generate temporary policies from the checked-in fixtures. No customer data or deployment access is needed.

```sh
lake build vowfox tests
v=.lake/build/bin/vowfox
d=scientific-guide/uncertainty
lake env .lake/build/bin/tests acceleration
lake env .lake/build/bin/tests preimages
lake env .lake/build/bin/tests potential
lake env .lake/build/bin/tests loss
python3 -B runtime/tests/acceleration.py "$v"
python3 -B runtime/tests/preimages.py "$v"
lake env lean -DwarningAsError=true "$d/Potential.lean"
python3 -B "$d/entitlements/cycles.py" "$v"
python3 -B "$d/entitlements/debits.py" "$v"
python3 -B "$d/entitlements/late.py" "$v"
python3 -B "$d/entitlements/surplus.py"
```

To check the earlier results, pass the executable built at `b93d126` to `cycles.py` with `--baseline`. Use `29f1d92` with `--baseline` for `debits.py` and `late.py`. These baselines differ because the first change established safety and the second found late counterexamples.

The [counted-run tests](../../tests/ProofTests/Acceleration.lean) inspect seven successive undo frames on both sides, check the reversible cap and inject a forged huge count, a missing solver response and a verifier that declines the proposed word. The [runtime suite](../../runtime/tests/acceleration.py) checks full replies on both packed policies, including saved stages, age, pending wakes, ordered requests and undo frames. The accompanying comparison archive contains the exact inputs, both sets of reports and a replay driver for the table. The checks concern the named builds and solver, without a claim about search performance in production.
