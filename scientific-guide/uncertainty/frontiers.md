# Which changes preserve a business process?

Two policies settle every new job in the same way. A job arrives from a previous edition with a revised quote. The same two policies now ask for different amounts. Whether a change is safe depends on where the comparison starts.

| Review question | Evidence to use |
| --- | --- |
| Did we remove a contractual protection? | Compare declarations, coverage, permissions and examples against the last approved sources with `diff`. |
| Does any execution from fresh give a different typed reply? | Use `diff --exact` within its supported interface. Use a replayed witness from either comparison to refute agreement. |
| Can we move every live case together? | Run `migrate --review` against the independent roster and both snapshots. Check changed requirements and outstanding work separately. |
| Is the customer's account of the process complete? | Ask about unresolved choices, validate the meaning of the inputs and test predictions on independently collected cases. |

This investigation uses Vowfox v0.4.0. The [command reference](../../docs/content/docs/verification/checks/commands.md#check-agreement-from-fresh) gives the interface. [Reproduction instructions](#reproduction) cover the experimental results.

## What if the saved case predates both versions?

The earlier edition in [the experiment](frontiers.py) accepts a quote and a revision independently, each between one and three units. One proposed successor [publishes the quote](cases/legacy.fox). Another publishes the revision. Both successors initialise the two amounts identically and neither can change them.

The ordinary comparison finds a disagreement on the typed record `quoted = 2, revised = 1`. Exact comparison checks five saved states and 25 representative transitions. Every new case gives the same answer in both versions, however many times the caller tries the inputs. We then created all nine records by running the earlier edition and fed the results into the two proposals. Six requests differed. A release rule requiring the same published amount for every holder must withhold the *whole* proposal. The three agreeing records do not make a release unit.

This is a test of a preservation requirement. The script does no installation. A change in the agreed entitlement could justify different amounts, but then the owner needs to specify the replacement obligation. That choice cannot be inferred by a state mapper.

## What the finite checker establishes

Let the saved state include every visible business field and undo frame. For a flow take the complete ordered population. A candidate set of such states must contain the requested root, either the initial state or a supplied live state. For each member and each public move, both evaluators must return the same observation and successor, and that successor must belong to the set. Two failed evaluations cannot discharge a transition. A refusal or a blocked order is a real reply.

This is the identity relation on a shared representation, a special case of a bisimulation between deterministic input/output machines. [Vaandrager, §3](https://sws.cs.ru.nl/publications/papers/fvaan/ConformanceTestingApartness.pdf) explains how matching responses and successors characterise agreement for Mealy machines. The [existing flow transfer](../../Fox/Flow/Transfer.lean) serves a different purpose. A graph may preserve reachable stage predicates while forgetting which input caused a transition or which work it issued. Swapping the two work lists on two otherwise identical self-loops preserves the unlabelled graph.

1. [Discovery](../../Fox/Equivalence/Explore.lean) explores complete saved states. A queue, a traversal order or a heuristic can propose a set. [The checker](../../Fox/Equivalence/Closure.lean) re-evaluates it, including start membership and every edge. The continuation argument is induction on an arbitrary finite input sequence. It contains no eight-step bound.
2. [The alphabet](../../Fox/Equivalence/Alphabet.lean) uses complete Cartesian products in declaration order. `tuples_iff` proves that these rows are exactly the valid numeric vectors for the supported domains. The two coverage lemmas connect valid rows to the ordinary and linked event constructors. Literal offers and currently available edit targets on **either** side augment linked inputs. Comparing only the intersection would conceal a revoked right.
3. [Ordinary turns](../../Fox/Equivalence/Ordinary.lean) compare the actual `Runtime.turn` results, including the ordered answer list, clock origin and next frame. The delay must agree at every member. A positive representative on each nonempty side of the expiry test suffices by [retiming](../../Fox/Application/ClockWindow.lean). A zero deadline needs zero and one. An untimed stage uses one. Testing zero alone would miss the difference between preserving a clock and resetting it. The theorem permits arbitrary exact ages at successive calls, covering the narrower set of physically consistent readings.
4. [Linked turns](../../Fox/Equivalence/Linked.lean) use `Linked.attempt`. Each visited population must have no active timers or pending expiry. Under that check, advancing the case and selecting the scheduling representative leave it unchanged for every delay. The theorem covers words over exposed moves at each state. Outside those moves the restricted comparison is undefined. It preserves committed or blocked results, records, ordered deliveries, completion and successor populations. Shared capacity makes per-case equality insufficient.

**Trust boundary.** Lean proves the implications of the checks for the typed machines and their specified alphabets. The CLI runs a compiled decision procedure. It relies on source loading, typing, schema matching and the codecs. It emits no standalone proof object tied to the two source closures. In JSON, `certified` and `contractsCompared` remain false. A reported difference must replay on the wire. Comparing arbitrary corrupt JSON, storage, deployment or unauthorised bypass is outside these results.

**Limits and negative controls.** Finite closure admits up to 512 enumerated open-port payloads per side, 512 saved states and 32,768 transitions per search. It requires the same checked population sizes, each at most 32. It requires compatible interfaces, finite payloads and no reachable timed flow states. The checks below can sometimes establish agreement outside that fragment. Fixed offers may contain keys. [Checker controls](ClosureTests.lean) remove the start or a successor, invalidate a visited state, change a reply, fail both submissions and exhaust both search budgets.

| Experiment | Observation |
| --- | --- |
| Rename a requirement on a looping heartbeat | Three states and twelve transitions close. The declaration diff still reports the edit. |
| Rewrite a five-minute deadline as 300,000 ms | Five saved frames, 35 transitions. Increasing a different handoff deadline by one minute instead changes a wake hint. |
| Change work only after the ninth step | Default search gives up after eight. Exact comparison returns the nine-step execution. |
| Change work only for rate 2 and units 1 | Varying one field at a time misses the change. The full product finds it on the first input. |
| Change one bench to two, with a fixed parcel offer | One case agrees. With two cases the second purchase distinguishes the versions. The one-bench control checks three and eight populations respectively. |
| Linked reservation with undo and print run with corrections | The unchanged controls close at 7 states with 23 transitions and 6 states with 26 transitions respectively. |

Counts are reproducible fixture measurements, including rejected or blocked attempts and representative time readings. They are neither a performance benchmark nor estimates of production frequencies.

## When can we avoid enumerating inputs?

Consider two integer decisions, one using `amount < 5000` and another using `amount <= 4999`. Enumerating all 50,000 allowed amounts exceeds the finite checker’s budget. Both comparisons test the same cut. Two truth values suffice if the selected answers agree for every input on each side.

Now write the second rule as `amount < 4999 or amount == 4999`. [Lowering](../../Fox/Equivalence/Guards.lean) leaves three distinct tests across the two versions. Treating them as independent allows, for example, an amount below 4,999 that fails to fall below 5,000. The two versions disagree on that row. The following partition removes it.

| Amount | Below 5,000 | Below 4,999 | Equal to 4,999 | Both decisions |
| --- | --- | --- | --- | --- |
| 1 to 4,998 | Yes | Yes | No | Auto |
| 4,999 | Yes | No | Yes | Auto |
| 5,000 to 50,000 | No | No | No | Review |

**Coverage.** A comparison of two integer terms with constant offsets is a test on their difference. An equality at `c` can change truth at `c` and `c+1`. A strict upper bound at `c` changes only at `c`. For any finite list of cuts, [`Arithmetic.point`](../../Fox/Equivalence/Arithmetic.lean) supplies a representative with the same strict comparisons as the original integer. Group the tests by difference, discard patterns incompatible with necessary conjuncts of the common route domain and take the product. A disjunction alone licenses neither branch as an assumption. `Arithmetic.covers` proves that every admissible assignment has a row in this product.

**Dependencies between differences.** In [the allowance example](guards/allowance.fox), let `x` be the claim and `y` the saved ceiling. Adding an exception for `x ≥ 40000` and `y ≤ 20000` to a rule requiring `x < y` cannot affect a payment. Adding the three inequalities in difference form gives `0 ≤ −20001`. [`Relations.possible_of`](../../Fox/Equivalence/Relations.lean) reuses the [timer matrix proof](../../Fox/Flow/Zone/Matrix.lean) to exclude negative cycles. A false equality contributes no bound, but the row can still be excluded if the other inequalities force that equality. Every admissible assignment survives this second check. Seven of the eight rows remain in the example.

Lower the exception's first threshold to 19,999. Exactly one pair now satisfies all three inequalities. The [search](../../Fox/CLI/Diff/Inputs.lean) traces the ceiling through one earlier write, proposes `SetLimit(20000)` followed by `Claim(19999)` and [replays both sides](../../runtime/tests/arithmetic.py). One issues `Pay(19999)` and the other issues `Refer`. A live review can instead use a ceiling already present in the saved frame. These proposals guide a bounded search. Only a replay establishes a difference.

**Results and limits.** On each surviving valuation [the checker](../../Fox/Equivalence/Symbolic.lean) pairs enabled arms in order, preserving repeated occurrences. Their evaluated results must agree throughout the cell. Comparing payments only at a representative amount would be unsound. A constant payment of one and a payment equal to the input agree at one. The [regression](../../runtime/tests/comparison.py) changes a copied amount to one and replays the difference in two steps.

The [exhaustive run](frontiers.py) compares 300,000 complete replies from six packed programs. Replacing the strict cut with an inclusive cut, isolating the equality and adding 73 to both sides all preserve the reply at every allowed amount. Moving either the direct or the shifted cutoff by one changes exactly the reply at 5,000.

Twenty ordered thresholds require 21 rows out of 1,048,576 combinations. The [limits](ArithmeticTests.lean) are 32 distinct lowered predicates and 1,024 product rows per rewritten route. Identical arms need no partition. Eleven independent binary tests still exceed the product limit. The subsequent matrix check uses at most six terms including zero. If adding domain terms would exceed that limit, it uses only the terms in the guards and zero. If those alone exceed it, the checker keeps the product. It can compare repeated tests on an opaque term such as `x*x` without knowing that a square is nonnegative. Residual impossible rows and different expressions for the same payment may still leave agreement open.

`Symbolic.sound` proves equality of the ordinary runtime machines. `Symbolic.prepared` carries this through the transition index used in applications. The preconditions include equal ordered route keys, domains, timer tables and undo behaviour. Unlike a result from fresh, machine equality applies to arbitrary saved frames. The inherited-quote test shows the converse fails.

For [bound models](../../Fox/Equivalence/Bound.lean), the argument uses substitution. Identical linked models make the same scheduling choices, including at ties and for unbounded delays. The identical-model shortcut removes source annotations and handler locations and requires equal journal specifications. The [journal decision argument](#when-can-two-journal-editions-share-a-history) also covers distinct bound models. The proof covers arbitrary future commands from the same complete book. It makes no finite-state assumption about identifiers.

### When can different expressions give the same answer?

A claim of `x` under a ceiling of `y` can pay `3*x - 2*x` instead of `x`. Paying `y` is a different proposal. It works on the branch `x == y`. On `x < y` the [live test](../../runtime/tests/arithmetic.py) starts with two accounts, finds a claim of one under a ceiling of two and replays payments of one and two. The difference withholds the replacement for both accounts.

For a retained cell $C$, let $A_C$ and $B_C$ be the two ordered lists of enabled answers. Write $E_\rho$ for evaluation in the input and saved record $\rho$. The obligation is

$$
  \forall \rho \in C,\quad \operatorname{map}(E_\rho,A_C) = \operatorname{map}(E_\rho,B_C).
$$

The [field comparison](../../Fox/Equivalence/Outputs.lean) accepts identical expressions directly. Two other arguments can discharge an equality.

1. **An identity for every assignment.** [Affine.sound](../../Fox/Equivalence/Affine.lean) assigns a common index to each distinct opaque term on either side. It translates integer constants, addition, subtraction and multiplication by literals. Lean normalises the difference and proves equality when the result is zero. Its variables can denote arbitrary integers, so assigning the actual values of both sides' opaque terms is legitimate even if the terms depend on each other. Independent numbering would identify `event.amount` and `state.amount` merely because each was first in its own list.
2. **An identity forced by the cell.** [Relations.forced_value](../../Fox/Equivalence/Relations.lean) adds the negation of the proposed equality to the guard values and required domain facts. If their difference bounds contradict it, the two expressions agree there. The six-term budget includes zero and gives the proposed endpoints priority. Dropping another term can lose a proof. Every concrete assignment still satisfies the retained facts. In particular, the checker cannot use an arbitrary branch of a disjunction.

**Exact rounding.** [The evaluator](../../Fox/Decision/Operator.lean) applies Mathlib’s floor, ceiling or nearest integer to the exact rational quotient. If the literal divisor $d$ is positive and divides the multiplier $k$, all three return $x(k/d)$ for any signed integer $x$. This covers `round_down(event.left * 2 / 2)`. Moving the multiplication outside changes the result at one. With denominator two the only nonzero remainder produces a tie. Since a tie rounds towards positive infinity, `round_half_up(x / 2)` equals `round_up(x / 2)` even at $x=-3$. The [optimiser](../../Fox/Equivalence/Affine.lean) uses the same floor term to represent both ceilings.

**Complementary shares.** For $k+r=nd$ and $d>0$, `round_up(x*k / d) + round_down(x*r / d) = x*n` for every integer $x$. Mathlib reduces the rational coefficients and splits each into its floor and fractional part. One third up and four sixths down therefore sum to the original. For nearest rounding the [reflection proof](../../Fox/Equivalence/Affine.lean) uses the parity of the reduced denominator. If the denominator is odd, an integer multiple cannot land exactly halfway. For a total of two, a quarter and three quarters round to one and two. The extra unit rules out unconditional reflection. Choices, products of two variables and unsupported divisions remain opaque.

**From values to decisions.** [Outputs.sound](../../Fox/Equivalence/Outputs.lean) lifts field equality through record tags, ordered requests and the full list of selected arms. Refusal codes must match. A list of length zero or greater than one still gives the same selection error. [Symbolic.decisions](../../Fox/Equivalence/Symbolic.lean) uses coverage of the original assignment to obtain equality of the complete decision. This feeds ordinary machines, timed participants and journals, including [live review](../../Fox/Migration/Review.lean). The executable reports `outputCells` only for successful checks that paired different answer expressions. It counts combinations, once each, across rewritten routes. These counts have no bearing on the number of reachable states.

The [Lean tests](../../tests/ProofTests/Outputs.lean) exercise signs, exact division, large constants, disjunctions, the loss of a repeated request and a change of order. See [reusable Lean results](lean-reuse.md) for the library theorems, import choices and remaining obligations.

### What can change while a clock is running?

Consider the [cold-chain gate](cold-chain/inspection.fox). A shipment passes if its reading is below eight degrees. At 300,000 ms a reading can decide the outcome. One millisecond later the inspection must start first. Recording a note in the same stage preserves the age. The [linked flow](cold-chain/flow.fox) checks populations of one and two shipments.

Two changes preserve the decision. Write `not (celsius >= 8)` in place of `celsius < 8` and write `300000ms` in place of `5min` in both the handler and the contract. The first change alters the decision tree. The second leaves the period unchanged but changes the stored syntax of the contract. A comparison of the entire bound models therefore fails. The joint guard partition has two cells. Both select the same outputs on each side.

**Sufficient condition.** The [linked comparison](../../Fox/Equivalence/Timed.lean) pairs participants in declaration order. It retains their schemas, nominal origins, invariants, completion tags, receipt rules and timer tables. Links, accepted inputs, offers, authorised edits, forbidden combinations and capacities must agree. Each pair of routes must have the same key, domain and undo flag. The [guard argument](../../Fox/Equivalence/Symbolic.lean) equates the ordered lists of evaluated answers under every admissible assignment. It retains multiplicity and therefore preserves failed selections and their diagnostics as well as successful answers.

There is a further dependency. The scheduler chooses representative readings using static information about which routes might commit and which timers can start only once. Even a rewrite preserving all concrete decisions can alter this analysis. The check compares both summaries. The proof transfers the concrete advance, the sampled advance, the largest overdue lag with its tie break and the lock on the first pending case. It then transfers admission, each participant turn, the linked cascade, capacity checks and the choice of clocks to reset or retain.

For models passing `Timed.check`, `Timed.attempt_eq` gives equality of the two typed step functions. Substitution gives equality of observation lists and final populations on every finite input word from a common population. `Timed.fromFresh` establishes equal initial populations too. `Timed.wake` covers the remaining milliseconds shown on a participant record. There is no bound on the delay or on the number of simultaneous clocks in this argument. The CLI still restricts the supplied population sizes and uses the same [guard limits](#when-can-we-avoid-enumerating-inputs) per rewritten route. [`Review.timed`](../../Fox/Migration/Review.lean) carries the result through a successful whole-population proposal.

**Where erasure is safe.** `Timed.erase_sound` removes the stored participant annotations *after* binding. Binding has already extracted the executable journal, timer and edit rules. Erasing source declarations before that step would lose information. Each edition must pass its own checks. An equivalence result says nothing about whether an altered requirement was authorised.

**Experiments.** The [checkpoint test](../../runtime/tests/timed.py) saved one shipment at age 300,000 and the other at zero. Sixty calls agreed after resumption, covering all thirteen readings at the selected on-time ages, notes and wakes up to $10^{30}$ ms. Changing the cut from eight to seven produced a two-call counterexample from another saved population. The second shipment registers and a reading of seven changes which request is issued. Changing five minutes to six let an arrival through where the old version required a wake one millisecond after the snapshot. The test reconstructed those histories and replayed the schedules against separately packed plans.

The [two-clock control](../../runtime/tests/comparison.py) opens A and B in the same batch. Reversing their declarations reverses their work at the common expiry, although both participants end up in the same stages. The first wake consumes the delay. The remaining wake has priority at zero delay. The [migration control](../../runtime/tests/review.py) saves the population between those two calls.

| Proposed edit at that cut | Result | Explanation |
| --- | --- | --- |
| Rewrite the units in the handler and contract | Eligible | B still has priority and resumption reproduces its exact reply. |
| Extend both periods to six minutes | Retained | B's immediate wake is no longer permitted. |
| Shorten both periods to four minutes | Eligible | B is already overdue in both editions. Its mandatory wake closes the last open participant and requests the same assignment. |
| Shorten both periods and remove the assignment | Retained | B reaches the same stage, but the human receives no work. |

**Agreement from a saved lock.** The third proposal fails from an earlier checkpoint. An answer after 240,001 ms can reach A in the five-minute edition. The four-minute edition requires A's wake first. After A has expired in the [saved population](../../runtime/tests/review.py), only B's wake at zero delay can advance the process.

The [closure proof](../../Fox/Equivalence/Pending.lean) checks every remaining delay and the winning case and alias. The scheduler rejects every other typed input without changing the saved population. The forced input must yield identical replies and successor populations. It must also reduce the number of overdue participants. Once the lock clears, this check requires every participant to have finished, all inlets to be closed and all timers to be inactive. Admission then depends only on the common input interface. This last argument reuses the [quiet-clock lemma](../../Fox/Equivalence/Linked.lean) and [host admission theorem](../../Fox/Flow/Host.lean).

`Pending.soundFrom` preserves every finite continuation, including an arbitrary number of rejected attempts. `Pending.drains` shows that supplying the required wakes reaches a settled population in at most one call per initially overdue participant. [`Review.pendingReload`](../../Fox/Migration/Pending.lean) combines the first result with approval of the entire roster and a successful target save. Review itself neither consumes the pending wakes nor executes their work.

[`Pending.completion`](../../Fox/Equivalence/Pending.lean) covers an infinite sequence of actual target attempts from the checked root. Assume that whenever the same participant in the same case stays selected from some point onwards, the host eventually submits its exact zero-delay wake. Every attempt either preserves the population or reduces the overdue count. Choose a point where that count attains its minimum along the sequence. No later population can differ. A remaining wake would now be selected forever, so the assumption would force another decrease. Thus both editions have settled, including every child. This gives no upper bound on wall-clock time or failed calls.

Two [controls](../../tests/ProofTests/Pending.lean) separate the premises. Resubmitting A's wake when B has priority leaves the identical unfinished population, so the host can starve B indefinitely. With one shared slot occupied by A, B's forced expiry fails in both editions. The graph rejects that pair even though the errors match. The argument applies to pending wake closure. Other checks that leave a participant awaiting a new external input need their own progress assumptions.

The [two-job test](../../runtime/tests/review.py) leaves B and C tied. If the second job can still open, its future deadlines distinguish the editions. Once the other job is complete, the two forced wakes suffice. Shortening C's period further makes C win over B even though both still display zero remaining time. That proposal fails. This proof assumes matching input schemas and offers, and excludes linked edits. What if a clerk must still file the result?

[`AfterWake.soundFrom`](../../Fox/Equivalence/AfterWake.lean) uses the forced step while a lock is present. In each unlocked state it requires all clocks to be inactive. An arbitrary delay then has the same effect as zero delay, and every case and fixed offer is checked. Inputs outside the offers are refused. This proof excludes open input domains and linked edits. The [filing example](../../runtime/tests/review.py) permits filing after the wake, even after a delay of $10^{30}$ milliseconds. Dropping the filing request in the new edition produces a two-call counterexample. Agreement on the forced step alone would have missed it.

## What should the interviewer ask?

In [the tender assessment](cases/assessment.fox), every version requires a cited reason before accepting a score. We varied the refusal reason and the work requested on success independently. Four candidate policies produced six pairwise comparisons and two distinct replayable probes. `ask` found a worst-case depth of two full answers. If we observe *only* whether each input commits, every candidate survives, even with both probes.

We checked `ask --auto` against a separate filter on individual confirmed facts. A commit leaves four candidates, a particular refusal reason leaves two, and an exact list of work on success leaves one. An incompatible second reason leaves none. The test data are synthetic. The [interview tests](../../runtime/tests/interviews.py) exercise three distinctions.

* An absent observation conveys no constraint. A confirmed empty work list forbids all requests. Confirming one request occurred leaves other requests open.
* An answer supplied by an owner concerns what *should* happen. A log describes what *did* happen. Preserve their provenance and show disagreements.
* A diagnostic probe assumes a frame. A question about a possible history needs a replayed prefix. When an arrival forces different schedules, ask about the two resulting business outcomes. A single input valid on only one side cannot be an ordinary `ask` row.

[Angluin's query model](https://people.eecs.berkeley.edu/~dawnsong/teaching/s10/papers/angluin87.pdf) separates asking about a word from challenging an entire hypothesis with a counterexample. Here no customer is assumed able to answer every possible question. A finite candidate list can be wrong in its entirety. Keep the approved baseline and cases outside the candidate-generating process. An agent should propose the next distinguishing case and record only the owner’s answer.

## Which information belongs in the language?

These are deliberately small design tests inspired by published processes. They are unsuitable as legal determinations. An external authority supplies facts such as a classification, an authenticated reviewer or the effective calendar date. A verifier can check the consequences without pretending to have established those facts.

### Corrections and the right to choose

[HMRC's VAT Notice 700/45, §§4.2–4.4](https://www.gov.uk/guidance/how-to-correct-vat-errors-and-make-adjustments-or-claims-vat-notice-70045) distinguishes the size of the aggregate error, a relative test, deliberate errors and an alternative reporting route. The [correction model](cases/correction.fox) takes a precomputed band and two flags. It leaves the separate route available even when adjustment is possible. Among twelve classifications and twenty-four follow-up choices, dropping the deliberate flag merges three pairs with different adjustment rights. Recording only the route actually taken would also hide that an alternative was legal.

The fixture says nothing about computing the net amount, the period, changing rates or the reliability of the classification. Before adding arithmetic, specify unit, rounding mode, intermediate precision, effective date and reversal semantics. For example, with rounding to the nearest cent and halves rounded up, two one-cent lines at 50% give two cents if rounded per line and one cent if rounded in aggregate. A generic numeric type cannot choose between them. The case for a new operator is an independently specified calculation that recurs across processes.

### Clarification, clocks and cancellation

[ICO guidance on access requests, pp. 29–30](https://cy.ico.org.uk/media2/5txar1ff/right-of-access.pdf) describes a clarification pause and the point at which time resumes. The [illustrative policy](cases/clarification.fox) deliberately permits one pause. That limit and the generation numbers are experimental choices. The calendar service owns calendar dates and the host schedules work. The process requests a timer, cancels generation zero, and requests generation one on resumption. A late notification for zero is refused, another pause is refused and only the current notification escalates. The two running states differ in their future rights.

This technique needs an explicit rule for a due date that the authority later corrects. Record the date of the underlying fact, when the office learnt of it and which decisions are final. A replay under new knowledge must not silently issue a second real payment. With two clocks there is an additional problem. If both expiry intervals overlap and either priority is possible, compare every allowed order before giving one unconditional answer. Preserve shared clock error as a joint constraint. Independent intervals may admit orders that a common clock rules out. The [clock window](../../Fox/Application/ClockWindow.lean) handles one ordinary reading. [History replay](observations.md#a-history-has-one-timeline) constrains multiple calls on one ordinary case. The [linked follow-up check](../../Fox/Equivalence/Followup.lean) compares continuations after a pending wake under the supported scheduling policy. Jointly uncertain observations across several linked cases remain outside that check.

### Evidence, identity and discretion

The [UK assessment summary guidance, paragraphs 24–25](https://www.gov.uk/government/publications/procurement-act-2023-guidance-documents-procure-phase/guidance-assessment-summaries-html) makes the explanation depend on the tender itself. The assessment fixture checks a boolean. Replacing the document with an unrelated one while retaining that boolean leaves every Fox input unchanged. The model cannot detect the substitution. A stronger interface would carry the tender revision, criterion, cited passage identity, attesting role and withdrawal event. Require the authorised role to confirm the relevance of the passage. Treat every admissible grade as an input from that role rather than teaching the evaluator to invent a grade.

[Approvals](../../docs/examples/approvals.fox) already stores a bounded roster and distinguishes duplicate votes. Two active badges can belong to one person. Two people can succeed each other in one office. Decide which identity counts, when membership is fixed and what survives revocation. An unbounded committee with arbitrary withdrawals needs more than a count. The [retention result](Retention.lean) exhibits the information cost for named withdrawals. Introduce a new collection operation only with semantics for those rights, including deletion and reuse.

## What survives composition, retry and release?

### A child may pass in isolation

An internal link can consume a child's work, block its successor on capacity or postpone delivery behind a wake. Preserve the child's assumptions about admissible callers, ordering, clocks, shared resources and fairness. Expose refusals, ordered work, completion conditions and correction rights. Check the parent discharges the assumptions before reusing a child guarantee. [Incer and colleagues](https://people.eecs.berkeley.edu/~sseshia/pubdir/nfm22.pdf) give a more general formal setting for composition and refinement. The existing [nested flow tests](../../tests/CLITests/Nested.lean) illustrate why carrying a local safety condition and transferring an eventuality are different obligations.

A small counterexample is an entry desk that always admits a pass holder in isolation. Under a shared seat limit a second holder can be blocked even though the same child code is in use. The [three-holder experiment](editions/) gives a five-attempt failure involving future pass sales. Pairwise testing of holders misses it. A useful next unit of reuse is an immediate safety guarantee under a named reservation assumption. Progress requires a separate environment argument. There is no general licence to lift a local temporal assertion to a parent.

### When can a parent reuse a child proof?

A [warehouse](../../docs/examples/dispatch/pack.fox) accepts a completion only for the parcel it is packing. A [replacement](substitution/pack.fox) drops the identity check and changes its written contract accordingly. The child alone changes. The [caller](substitution/flow.fox) admits a sale of X and a completion for X. Its sale desk asks the warehouse to prepare that same parcel. Hence every completion that reaches a waiting warehouse names the right parcel. Other orders may occupy the only bench.

**Local argument.** Write $S_i$ for the slots of participant $i$ at block boundaries. An input block in $I_i$ is an ordered list of messages. An output block in $O_i$ is the ordered work of one decision. The [child check](../../Fox/Equivalence/Delivery.lean) starts at every slot in $S_i$ with each block in $I_i$. Both versions must agree on every intermediate answer, including any refusal reason. Each committed decision must issue an output block in $O_i$. A refusal stops the cascade. Completing a block must return to $S_i$, which includes the initial slot. A temporary slot inside a block need only handle its remaining suffix.

**Discharge by the parent.** Each public offer must be covered as a singleton. For every possible output block, route the requests through the actual links. For each recipient, keep the messages addressed to it in order, preserving repetitions. Each nonempty projection must belong to that recipient's $I_i$. The two editions must agree on role order, wiring, offers, forbidden combinations, finish conditions, receipt rules and capacities. [`assemble` and `rebind`](../../Fox/Equivalence/Composition.lean) let another parent reuse the local proofs after discharging those assumptions. The [Lean tests](ClosureTests.lean) change resource limits, cross two payloads, split and reverse blocks, and insert a duplicate message.

**Queue invariant.** Each participant can process its projection of the remaining queue from its current slot with matching answers. A delivery consumes exactly the first message of its recipient's projection. The lemma `fifo` proves that routing appends the new messages to the tail. The lemma `append` permits that extension even while a participant is midway through an earlier block. Induction on the runtime's remaining delivery budget preserves the invariant, including refusal and exhaustion. Once the queue empties, every slot belongs to its boundary set. Concrete fields survive the final key normalisation unchanged.

**Lifting to a population.** The [locality theorem](../../Fox/Equivalence/Locality.lean) uses equality of proposals before admission. Shared capacity examines the same proposed population on both sides. A block discards the entire proposal. A commit changes just the selected case, preserving coverage of every case. Induction over future calls gives agreement for any population size. From a saved cut [migration](../../Fox/Migration/Review.lean) requires coverage of the whole roster.

The [discovery procedure](../../Fox/Equivalence/Assumptions.lean) starts with the offers, inserts new state and input pairs in a work queue and follows emitted requests. It uses just the original version to propose sets. An independent check of both versions must succeed. The command recomputes these sets for each invocation and shares the result across all declared sizes. The JSON report describes the assumptions. It is not a portable proof. No supplied file or cache is trusted.

**Dispatch experiment.** The [small graphs](frontiers.py) contain three populations for one order and eight for two. With one bench each order is fresh, waiting or ready, and at most one waits. Every assignment of fresh and ready is reachable by finishing the chosen orders one by one. A remaining order can then take the bench. For $n\geq 1$ the count is therefore $2^n+n2^{n-1}$. These are counts of labelled populations, before any symmetry reduction.

| Orders | Reachable populations | Local slots checked | Local state and input pairs |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 5 | 8 |
| 2 | 8 | 5 | 8 |
| 12 | 28,672 | 5 | 8 |
| 32 | 73,014,444,032 | 5 | 8 |

The last two counts are calculated. The earlier comparison stopped at its 512-state limit on twelve orders. The new comparison checks two sale slots with one input each and three warehouse slots with two inputs each. The [live experiment](../../runtime/tests/composition.py) stores order 32 holding the bench. All 64 calls from that cut agree, with 63 blocks and one collection. Each resumed call uses a delay of $10^{30}$ ms. There are no clocks in this fragment.

| Parent change | Evidence |
| --- | --- |
| Offer completion for Y | Buy X, complete Y. The original blocks and the replacement collects X. |
| Offer a purchase of Y | Buy Y, complete X. The private link prepared Y. The replacement collects Y. |
| Add a second bench on just one side | Buy X in two cases. Only the version with a second bench admits the second purchase. |
| Queue matching pairs for X and Y | Six boundary slots and twelve state and block pairs suffice for all sizes. |

### What if two messages carry the same parcel?

In the [paired dispatch](substitution/paired/flow.fox), preparing X and confirming Y are separately possible. The caller only issues the pairs XX and YY. The [original](substitution/paired/pack.fox) withholds collection for unequal values. The replacement collects the prepared parcel unconditionally. Treating the messages independently creates an impossible disagreement. The two ordered input blocks remove it. In this example the warehouse can save a fresh slot or a ready slot for either parcel. Its temporary waiting slot cannot occur at a completed call.

Route the confirmation through a [third participant](substitution/paired/via-relay.fox). The warehouse now receives two separate blocks. Its local assumptions lose the correlation. [Case closure](../../Fox/Equivalence/CaseClosure.lean) checks a whole order before admission, retaining every participant in that order. It starts with the blank case and compares the proposals on every public offer after discarding any ordinary proposal that exceeds a resource limit by itself. Each surviving proposal includes the complete ordered external work and the proposed case. Both sides must succeed and every successor must be in the table. Three cases and six transitions close. The same locality theorem lifts this argument to the population.

For $n$ labelled orders without a shared limit there are $3^n$ possible populations. Each order is fresh, completed for X or completed for Y. [Independent executions](frontiers.py) cover the $2n$ public calls from each population for $1$ through $4$ orders, giving 852 comparisons per wiring. Each population is reached by one canonical history. The [checkpoint tests](../../runtime/tests/composition.py) also compare 64 calls after order 32 has completed.

Allow the mixed pair XY. In either wiring a single purchase now distinguishes the two versions. There is a further qualification. If the proposed batch occupies two places while the gate permits only one, both versions block. The [admission experiment](admission.md) adds an independent notice desk. Three case states suffice for twelve orders with 28,672 reachable populations. Widening the original gate to two exposes the difference. A failed local comparison alone cannot establish a public difference.

**Limits.** Both methods require fixed offers without open inlets, timers or edits. Block discovery allows 512 concrete boundary slots with empty undo stacks and nonnegative fields, 512 message occurrences across distinct input blocks, 32,768 potential message steps and 32,768 output occurrences. Case closure allows 512 states, 512 offers and 32,768 transitions. It can still explore a proposal that other cases would block. The CLI checks declared sizes up to 32 cases. Neither theorem establishes progress or physical delivery.

### Retry identities are observable

[Stripe's API documentation](https://docs.stripe.com/api/idempotent_requests) illustrates why the retention period and payload matching policy are business-relevant when retrying an operation. Vowfox's journal semantics are its own. [Checkpoint experiments](assessment.md#what-must-survive-a-correction) distinguish histories with the same current credits by retrying one earlier ID. Deleting the ID at an arbitrary horizon would change an answer.

[The journal experiment](frontiers.py) changes who may correct a receipt in [printing.fox](../../docs/examples/printing.fox), updating the edited version's own examples as well. Both sources check successfully. We independently submit the same open, count, duplicate count and conflicting reuse of the count ID. The first four replies are identical. We then propose a correction to receipt `r`, once as the press and once as the desk, keeping the prefix fixed. Both permissions reverse. One of these two questions suffices for `ask` to distinguish the editions. This finite witness uses the same ID and issuer on each side.

### When can two journal editions share a history?

Fix the book $B=(s,H,C)$. Here $H$ records every accepted ID and command in order. A command includes its actor, target and amount where applicable. $C$ names each progress receipt and its current credit, including zero after reversal. The caller also keeps the key dictionary needed to render names. An attempt $x$ uses one ID and command on both sides. A refusal leaves $B$ unchanged.

**Sufficient condition.** Keep the schemas, invariants, timer tables and resolved journal operations fixed. For adjustments these operations read the pending state tags, progress event, remaining and total fields, upper bound and authority for each kind of edit. Require the [symbolic comparison](../../Fox/Equivalence/Symbolic.lean) to pair the ordinary routes. A commitment's name and the spelling of an equivalent guard may change. The two sources must still satisfy their respective contracts.

**Argument.** Write $T_i(B,x)$ for the checked answer or error and the next book under edition $i$. Decisions on ordinary events agree by the route argument. The same progress event subtracts the same remaining quantity and creates the same credit under the same ID. For adjustments, authority, lookup and replacement read equal data. Both sides test the same invariant and balance. Duplicate and conflict detection consult the original commands before these operations, even after a reversal. Thus $T_1(B,x)=T_2(B,x)$ on every book and typed post. Substitution in the iteration gives equal answers and equal books after every prefix. The argument does not bound the number of receipts, the vocabulary of IDs or the length of a run.

The [Lean proof](../../Fox/Equivalence/Journals.lean) separates `posted` for one checked post, `history` for reconstruction of the committed prefix and `sound` for arbitrary subsequent attempts. For a prefix accepted by the first edition, `resumed` combines these results with [checkpoint continuation](../../Fox/Portable/Checkpoint.lean). Replaying the first edition from its committed history agrees with resuming the second from a compact checkpoint after every turn. For supplied live books, [`journalReload`](../../Fox/Migration/Review.lean) uses successful encoding and the roster theorem to connect each exact reload, including the key dictionary, to continuation agreement. This argument assumes trusted saved data. It does not infer a real history from a checksum.

**A necessary condition for changing authority.** Suppose a press has corrected count `r` under edit ID `fix`. The next edition allows only the desk to correct. The original book returns `Duplicate` for the identical edit. No consistent book under the new authority can return that answer. Retain the ID and the stored post must differ, so the reply is `ConflictingId`. Remove the ID and the retry fails on authority. The proof `lostRetry` covers both cases. The key point is the identity of **the accepted edit**, distinct from the receipt it targeted. Even a conversion preserving the record and every current credit can fail this test.

The compact wire format reconstructs an adjustment's actor from its edition. Decoding the original bytes with the proposed rules could therefore silently reassign an edit. [Live review](../../Fox/CLI/LiveReview.lean) loads the original under its own rules, checks for revoked posts and privately round-trips the proposed encoding. A revoked post yields `incompatiblePost`. A future disagreement yields `witness` with the offending case and replayed replies. Neither result issues a replacement for any case.

**From a proof to every replacement.** Two owners with identical books can share a comparison. They still need distinct checkpoints. [`Reissue.complete`](../../Fox/Migration/Reissue.lean) proves that a successful batch after approval covers the roster and reloads each owner's book and dictionary. `Reissue.blocked` shows that one failed save blocks the batch, even after a successful prefix. The [CSLib experiment](cslib/) carries the result through repeated compaction for consistent, aligned books. The [CLI test](../../runtime/tests/journals.py) checks three owners, two comparisons and three distinct scopes.

**Experiment.** In [the print run](../../docs/examples/printing.fox) rename the commitment, replace `event.left < left` by `not (event.left >= left)` and save `event.left + 0`. The comparison checks nine paired routes, including four guard combinations on the rewritten route. Just one selects the changed expression. With only the addition of zero, the previous executable at `5428e1f` returned `inconclusive`. Both fresh comparison and live review now establish agreement. Its general conclusion is independent of the following finite experiment.

Start 32 jobs at 12 copies and record eight remaining under receipt `r`. Amend the total to 15 or 16 and back to 12 five times. Each job has the same state and single credit of four. The $2^5$ amendment histories differ. Retry each of the five outward amendments with amount 15, retry `r`, change its payload under the same ID, then correct `r` to two with a fresh ID. The [experiment](frontiers.py) compares the complete business replies from both editions under full replay and checkpoint restart. The 256 calls in each run give 112 duplicates, 112 conflicts and 32 commits. The [regressions](../../runtime/tests/journals.py) also retry after reversal, distinguish a missing target from a reversed one and check a saved case whose next generated ID is already in use.

**Limits.** The [journal regression](../../runtime/tests/journals.py) changes only the quantity sent to a ledger. Both editions record one remaining copy and give the same credit, yet one requests two copies from the ledger. The distinguishing post replays from fresh and from a checkpoint. Splitting the count into a third rounded up and two thirds rounded down now passes both comparisons. Two sixths and four sixths, both rounded to nearest, also pass. Writing the amount as `round_down((event.left + event.left) / 2)` leaves both comparisons inconclusive. The numerator has no literal multiplier. When an equality proof fails, [search](../../Fox/CLI/Diff/Journal.lean) can exhibit a difference but cannot approve a replacement. It retains the full common prefix and tries fresh IDs, duplicate requests, conflicting reuse and corrections of actual receipts. It visits at most 128 histories per root, looks six posts ahead and shares a limit of 4,096 candidate posts across the live roster. It samples receipt targets and payloads. A new post avoids every accepted ID, even after reversal. Each distinguishing live continuation has to replay through both scoped checkpoint interfaces. Only the business replies enter the comparison.

### Release is a separate decision

[Camunda's timer migration example](https://docs.camunda.io/docs/components/concepts/process-instance-migration/) demonstrates that preserving a subscription can preserve an old deadline even after the definition changes. The [local timing experiments](editions/) compare preserving and changing the original expiry. The choice needs an owner.

The [live review](../../Fox/CLI/LiveReview.lean) accepts a roster independent of either snapshot. Both batches must supply each case exactly once. The saved data must still match. The input pair determines the direction of migration. A source label alone cannot authorise it. [The proof](../../Fox/Migration/Review.lean) connects the existing roster theorem to per-root evidence. For linked cases the root is the entire population. A per-case comparison would miss the third holder blocked by a reduction from three seats to two. The [regression](../../runtime/tests/review.py) replays the disagreement five arrivals after the first issue.

Ordinary cases retain their exact readings and stacks. Linked flows keep the whole ordered checkpoint. Receipt journals retain command IDs, payloads, credits and the key dictionary. Each new checkpoint is decoded before the complete proposal is returned. The [clock experiment](#what-can-change-while-a-clock-is-running) covers a checkpoint saved while a second expiry still has priority. The reviewer reconstructs both sides privately and returns a candidate checkpoint only after the whole roster passes.

The [permit example](permits/split.fox) separates initial review from appeal using the old round number. [Conversion](../../Fox/Migration/Conversion.lean) requires one target for every old record and a left inverse, including for records in an undo stack. The [live test](../../runtime/tests/live_layout.py) swaps the two destinations. This still gives a reversible map, yet the overdue appeal issues the wrong escalation. The whole roster stays on its current edition. See the [limits on record domains](../../docs/content/docs/verification/generated-code/migrate.md#change-the-representation-of-a-live-case).

An [offline check](../../docs/content/docs/verification/checks/commands.md#recheck-a-replacement-offline) can reproduce exact replacements from independently supplied plans and a snapshot. Ordinary and linked checks may repeat the bounded search. The journal check reconstructs the evidence directly. Neither a conversion nor a negotiated change in amount can use this protocol.

By default the review requires the existing representation and future decisions to agree. Its assumptions include an authentic complete roster and snapshots tied to the correct sources. Neither a stale host view nor undelivered work can be repaired here. The host checks the same roster, clock references, pending work and saved values at atomic publication. A deliberate change to a right needs an explicit comparison. The following experiment supplies one for a quantity in an outgoing request.

### When equality breaks a promise

A club promises its three existing members one or two additional points **per credit**. Each validation and each claim used to earn ten. Validation happens on demand or immediately before an arrival more than thirty minutes after opening. The [holders](entitlements/holders.json) are pending in three different tiers. The [business promise](entitlements/promise.fox) is a third input, held fixed while the proposed process varies.

| Compared with [edition one](entitlements/before.fox) | Exact review | Review under the promise |
| --- | --- | --- |
| The unchanged process | Eligible | Retained. Even the first credit misses the increase. |
| [Eleven on validation and twelve on claim](entitlements/approved.fox) | Retained | Eligible. Each change is within the approved interval. |
| [Only tier three still earns ten on claim](entitlements/loss.fox) | Retained | Retained. The first permitted difference precedes the loss. |

All three processes passed their own checks with 13 of 13 routes covered in each. Their source certificates verified separately. Holding the processes fixed and reducing the permitted increase to one point also rejects the second proposal. This separates who states the obligation from who writes the candidate. A checker cannot authenticate the owner's decision or infer the direction of benefit. A second example in the [regression](../../runtime/tests/entitlements.py) requires a lower fee.

The successful run checked three distinct roots. Each closure contained three frames and 24 representative transitions. On the failing proposal, isolating the members gave two passes and one failure. All six orders of the current rows withheld the entire replacement. The shortest witness is one late `Desk.Claim` at age 1,800,001 ms. Its first answer gives eleven instead of ten. Its second gives ten in both editions. Stopping at the first differing reply, or accepting identical replies without testing them, would obscure the actual loss. With automatic validation removed, two calls exhibit the same result. Both witnesses replay against independently packed plans.

**What is proved.** For a port with a clause, relate two requests when their names match, the distinguished integer field occurs once on each side, all other positions agree and the ordered pair of quantities satisfies the predicate. Other requests require equality. Lift this relation pointwise to ordered work, then to answers and finally to turns. Every level preserves length. A refusal retains its reason. A commit retains its state. In particular a request cannot move from a timeout answer to the following decision, even if an observer flattening both lists would see the same work.

The [Lean argument](../../Fox/Migration/Entitlement.lean) keeps a common frame for both machines. It reuses the ordinary age representatives because the clause depends only on the two requests. Moving to a different age on the same side of expiry preserves both answer lists and shifts the entry readings together. Closure and induction give two defined runs with related replies, equal final frames and equal delays for any finite word over the supplied alphabet at arbitrary exact ages. [`Review.entitlements`](../../Fox/Migration/Review.lean) applies that result to every holder of an installed typed proposal. The CLI supplies the finite alphabet and checks a proposed closure at every distinct root. The command returns a read-only proposal. The theorem concerns typed models, so the result carries no independent certificate for the source, snapshots or host.

**Where the promise can be empty.** The [front end](../../Fox/CLI/Entitlements.lean) requires two replayed witnesses of sensitivity within each declared range. With one input fixed, varying the other must change truth, in both directions of this test. This excludes tautologies, impossible conditions and predicates that only mention an argument syntactically. It does not assert that every old quantity admits an improved value. For example, an increase at the maximum may be impossible. Closure checks all actual occurrences.

There is also a separate search for a feasible use of each clause somewhere in the roster. A holder can be finished. A holder already past expiry cannot move back to an earlier age. At each frame the search tries immediate delivery and, if still available, the first overdue millisecond. An earlier arrival at the same frame can wait until any later reading. When all three holders had already passed a deadline that cancelled their credits, the command withheld approval. One holder at exactly thirty minutes restored a possible use. The search can only withhold a result. Its 32,768-transition budget and the conservative all-ages closure can leave a safe change unresolved.

**A promise across turns.** Paying nine plus thirteen in place of ten plus ten satisfies a two-point aggregate increase but violates the first per-credit floor. The [credit example](paired-credits.md) compares sums in disjoint groups of any fixed size from two onwards. The [projection theorem](../../Fox/Migration/Entitlement/Amounts.lean) covers each completed group even with other ports interleaved. A running floor or ceiling instead protects every cumulative prefix from the cut. Paying thirteen first and nine second meets the running floor at both steps.

**Boundary.** These are independent ordinary cases with unchanged representation, an enumerable input alphabet and one selected `Int` field per designated port. A group promise allows an individual loss, including on an incomplete final group. It cannot require completion. For a single running floor the [checker](../../Fox/Migration/Entitlement/Potential.lean) can prove a lower bound at each frame. The [fallback](../../Fox/Migration/Entitlement/Balance.lean) can retain up to 32 units of favourable surplus on simple floors and ceilings. [Late losses](boundaries.md#when-can-review-explain-a-late-loss) can require many repetitions of a feasible cycle. Exact replay distinguishes a genuine loss from a failed bound. Exhaustion can leave a policy unresolved. A joint office capacity, a choice of remedies, a journal correction or changed scheduling requires a different relation.

## Is Fox adequate for a particular process?

Start with an independently reviewed catalogue of legal histories, actor choices, observations and obligations. Relate each possible real history to its saved representation. Require every permitted next move to have the intended response and a related successor. Check the reverse direction for actions the model introduces. If an actor may choose, compare sets of permitted outcomes and identify who resolves them. A deterministic implementation that always chooses one legal option may erase an owner's right. For each required eventuality state what the environment must eventually supply.

A practical refutation needs only two legal histories with the same available record and an allowed continuation requiring different answers. Examples above use a stale timer, deliberate error and withdrawn evidence. Either supply the missing observation, keep more history or have the owner change the obligation. No verification technique can decide between those remedies from the current specification alone. The result is a conditional adequacy argument for a named process. For an organisation of unrestricted complexity there is no such blanket result.

For larger numeric domains, [Veanes and Bjørner](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/psi2015.pdf) give relevant results on symbolic transducers. The current guard argument is deliberately sufficient. The arithmetic argument handles integer cuts, some joint inequalities and affine output identities. General nonlinear identities and mixed rounding modes remain open. Extending this approach to multiple clocks, live identifiers and unbounded undo needs additional transfer arguments.

## How to measure readability

[Mendling, Strembeck and Recker](https://research.wu.ac.at/ws/portalfiles/portal/38073431/DSS12-factors.pdf) studied process comprehension through questions. A comparable Vowfox study should test prediction on held-out histories. There are no human results in this investigation.

Use the [reader pilot](reader-pilot.md) to prepare matched tasks for domain owners and engineers. Randomise the representation across independent scenarios, counterbalance their order and separate familiarity with formal notation from knowledge of the domain. Score decision, ordered work, remaining rights and confidence separately. A reviewer who correctly predicts the next decision may still miss a lost permission. Measure high-confidence errors, omissions and time separately. A comparison of generated text with the same model's predictions would measure agreement inside one system.

## Reassessment after implementation

Ordered blocks preserve correlations within a single decision. Case closure extends the argument through a relay. Its remaining cost is the joint state space of one case, which can still grow exponentially in the number of participants.

| Question | Result and boundary |
| --- | --- |
| Can equivalent rates be recognised? | The [journal tests](../../runtime/tests/journals.py) cover complementary thirds, fifths and reducible sixths. A tie can still change a payment. [Affine numerators](../../runtime/tests/arithmetic.py) allow some sums inside a division. Equality of real-valued sums alone does not justify moving rounding across addition. |
| Can all open orders move? | [Live case closure](admission.md#which-orders-still-need-the-old-rule) can cover a population even when a new order would distinguish the policies. An uncovered case blocks the batch. |
| What if a timer is overdue? | The [follow-up example](followup/) compares the next active reminder under the zone dispatcher after the required wakes. |
| Can a changed record or payment preserve a promise? | The [symbolic conversion](../../Fox/Migration/Representation.lean) covers a class of invertible arithmetic changes without a balance enumeration. [Some guarded splits](instalments/README.md) now admit symbolic checks. [Running floors](paired-credits.md) can close using a finite lower bound. A failed search still needs [separate evidence](boundaries.md). |
| Can people apply the rules? | The [interview tests](../../runtime/tests/interviews.py) distinguish missing answers, gains and losses by source. Human comprehension requires the [reader pilot](reader-pilot.md). |

The experiments support keeping decision semantics, evidence and deployment separate. They give no reason to add another target-language generator, a timer service, a storage engine or a new syntax for each industry. They establish specific preservation results and counterexamples. They cannot establish that an unmentioned business obligation has been captured.

## Reproduction

Run from the repository root using its Lean toolchain, Z3 and Python 3.11 or later with assertions enabled.

```sh
lake build vowfox
python3 runtime/tests .lake/build/bin/vowfox
bash scientific-guide/uncertainty/check.sh
```

The [comparison regressions](../../runtime/tests/comparison.py) use independently packed versions of each example to replay witnesses. The [case studies](frontiers.py) run local sources and synthetic inputs. They send no work externally. The full uncertainty script includes the case studies, memory checks and earlier migration experiments.

To reproduce the individual source proofs for the four case studies and the three rewards processes, run the following in the same checkout. Keep each certificate with its input. The migration contract is a relation between two processes and goes to `migrate --review` separately.

```sh
set -e
out=$(mktemp -d)
d=scientific-guide/uncertainty
for source in "$d"/cases/*.fox "$d"/entitlements/before.fox \
    "$d"/entitlements/approved.fox "$d"/entitlements/loss.fox; do
  dir="$out/$(basename "$source" .fox)"
  mkdir -p "$dir"
  lake env .lake/build/bin/vowfox prove --out "$dir" "$source"
  lake env .lake/build/bin/vowfox verify "$source" "$dir"/*.lean
done
```
