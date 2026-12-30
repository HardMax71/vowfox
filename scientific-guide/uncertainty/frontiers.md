# Which changes preserve a business process?

Two policies settle every new job in the same way. A job arrives from a previous edition with a revised quote. The same two policies now ask for different amounts. Whether a change is safe depends on where the comparison starts.

| Review question | Evidence to use |
| --- | --- |
| Did we remove a contractual protection? | Compare declarations, coverage, permissions and examples against the last approved sources with `diff`. |
| Does any execution from fresh give a different typed reply? | Use `diff --exact` within its supported interface. Use a replayed witness from either comparison to refute agreement. |
| Can we move every live case together? | Check the complete population against an independent roster, the proposed transformation, old rights, new joint obligations and the current snapshot. |
| Is the customer's account of the process complete? | Ask about unresolved choices, validate the meaning of the inputs and test predictions on independently collected cases. |

This investigation uses the source checkout after v0.3.1. The [command reference](../../docs/content/docs/verification/checks/commands.md#check-agreement-from-fresh) gives the interface. [Reproduction instructions](#reproduction) cover the experimental results.

## What if the saved case predates both versions?

The earlier edition in [the experiment](frontiers.py) accepts a quote and a revision independently, each between one and three units. One proposed successor [publishes the quote](cases/legacy.fox). Another publishes the revision. Both successors initialise the two amounts identically and neither can change them.

The ordinary comparison finds a disagreement on the typed record `quoted = 2, revised = 1`. Exact comparison checks five saved states and 25 representative transitions. Every new case gives the same answer in both versions, however many times the caller tries the inputs. We then created all nine records by running the earlier edition and fed the results into the two proposals. Six requests differed. A release rule requiring the same published amount for every holder must withhold the *whole* proposal. The three agreeing records do not make a release unit.

This is a test of a preservation requirement. The script does no installation. A change in the agreed entitlement could justify different amounts, but then the owner needs to specify the replacement obligation. That choice cannot be inferred by a state mapper.

## What the finite checker establishes

Let the saved state include every visible business field and undo frame. For a flow take the complete ordered population. A candidate set of such states must contain the initial state. For each member and each public move, both evaluators must return the same observation and successor, and that successor must belong to the set. Two failed evaluations cannot discharge a transition. A refusal or a blocked order is a real reply.

This is the identity relation on a shared representation, a special case of a bisimulation between deterministic input/output machines. [Vaandrager, §3](https://sws.cs.ru.nl/publications/papers/fvaan/ConformanceTestingApartness.pdf) explains how matching responses and successors characterise agreement for Mealy machines. The [existing flow transfer](../../Fox/Flow/Transfer.lean) serves a different purpose. A graph may preserve reachable stage predicates while forgetting which input caused a transition or which work it issued. Swapping the two work lists on two otherwise identical self-loops preserves the unlabelled graph.

1. [Discovery](../../Fox/Equivalence/Explore.lean) explores complete saved states. A queue, a traversal order or a heuristic can propose a set. [The checker](../../Fox/Equivalence/Closure.lean) re-evaluates it, including start membership and every edge. The continuation argument is induction on an arbitrary finite input sequence. It contains no eight-step bound.
2. [The alphabet](../../Fox/Equivalence/Alphabet.lean) uses complete Cartesian products in declaration order. `tuples_iff` proves that these rows are exactly the valid numeric vectors for the supported domains. The two coverage lemmas connect valid rows to the ordinary and linked event constructors. Literal offers and currently available edit targets on **either** side augment linked inputs. Comparing only the intersection would conceal a revoked right.
3. [Ordinary turns](../../Fox/Equivalence/Ordinary.lean) compare the actual `Runtime.turn` results, including the ordered answer list, clock origin and next frame. The delay must agree at every member. A positive representative on each nonempty side of the expiry test suffices by [retiming](../../Fox/Application/ClockWindow.lean). A zero deadline needs zero and one. An untimed stage uses one. Testing zero alone would miss the difference between preserving a clock and resetting it. The theorem permits arbitrary exact ages at successive calls, covering the narrower set of physically consistent readings.
4. [Linked turns](../../Fox/Equivalence/Linked.lean) use `Linked.attempt`. Each visited population must have no active timers or pending expiry. Under that check, advancing the case and selecting the scheduling representative leave it unchanged for every delay. The theorem covers words over exposed moves at each state. Outside those moves the restricted comparison is undefined. It preserves committed or blocked results, records, ordered deliveries, completion and successor populations. Shared capacity makes per-case equality insufficient.

**Trust boundary.** Lean proves the implications of the checks for the typed machines and their specified alphabets. The CLI runs a compiled decision procedure. It relies on source loading, typing, schema matching and the codecs. It emits no standalone proof object tied to the two source closures. In JSON, `certified` and `contractsCompared` remain false. A reported difference must replay on the wire. Comparing arbitrary corrupt JSON, storage, deployment or unauthorised bypass is outside these results.

**Limits and negative controls.** Exact mode admits up to 512 enumerated open-port payloads per side, 512 saved states and 32,768 transitions per search. It requires the same checked population sizes, each at most 32. It withholds agreement for incompatible interfaces, open key or instant fields, standalone journals and reachable timed flow states. Fixed offers may contain keys. [Checker controls](ClosureTests.lean) remove the start or a successor, invalidate a visited state, change a reply, fail both submissions and exhaust both search budgets.

| Experiment | Observation |
| --- | --- |
| Rename a requirement on a looping heartbeat | Three states and twelve transitions close. The declaration diff still reports the edit. |
| Rewrite a five-minute deadline as 300,000 ms | Five saved frames, 35 transitions. Increasing a different handoff deadline by one minute instead changes a wake hint. |
| Change work only after the ninth step | Default search gives up after eight. Exact comparison returns the nine-step execution. |
| Change work only for rate 2 and units 1 | Varying one field at a time misses the change. The full product finds it on the first input. |
| Change one bench to two, with a fixed parcel offer | One case agrees. With two cases the second purchase distinguishes the versions. The one-bench control checks three and eight populations respectively. |
| Linked reservation with undo and print run with corrections | The unchanged controls close at 7 states with 23 transitions and 6 states with 26 transitions respectively. |

Counts are reproducible fixture measurements, including rejected or blocked attempts and representative time readings. They are neither a performance benchmark nor estimates of production frequencies.

## What should the interviewer ask?

In [the tender assessment](cases/assessment.fox), every version requires a cited reason before accepting a score. We varied the refusal reason and the work requested on success independently. Four candidate policies produced six pairwise comparisons and two distinct replayable probes. `ask` found a worst-case depth of two full answers. If we observe *only* whether each input commits, every candidate survives, even with both probes.

The experiment separately filters the candidate rows on individual confirmed facts. A commit leaves four candidates, a particular refusal reason leaves two, and an exact list of work on success leaves one. An incompatible second reason leaves none. The test data are synthetic. The current CLI accepts complete replies. A future partial interface should preserve three distinctions.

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

This technique needs an explicit rule for a due date that the authority later corrects. Record the date of the underlying fact, when the office learnt of it and which decisions are final. A replay under new knowledge must not silently issue a second real payment. With two clocks there is an additional problem. If both expiry intervals overlap and either priority is possible, compare every allowed order before giving one unconditional answer. Preserve shared clock error as a joint constraint. Independent intervals may admit orders that a common clock rules out. The current [clock window](../../Fox/Application/ClockWindow.lean) handles a single ordinary reading. The next proof for linked exact comparison should cover a common delay and the full sequence of simultaneous wakes on both versions.

### Evidence, identity and discretion

The [UK assessment summary guidance, paragraphs 24–25](https://www.gov.uk/government/publications/procurement-act-2023-guidance-documents-procure-phase/guidance-assessment-summaries-html) makes the explanation depend on the tender itself. The assessment fixture checks a boolean. Replacing the document with an unrelated one while retaining that boolean leaves every Fox input unchanged. The model cannot detect the substitution. A stronger interface would carry the tender revision, criterion, cited passage identity, attesting role and withdrawal event. Require the authorised role to confirm the relevance of the passage. Treat every admissible grade as an input from that role rather than teaching the evaluator to invent a grade.

[Approvals](../../docs/examples/approvals.fox) already stores a bounded roster and distinguishes duplicate votes. Two active badges can belong to one person. Two people can succeed each other in one office. Decide which identity counts, when membership is fixed and what survives revocation. An unbounded committee with arbitrary withdrawals needs more than a count. The [retention result](Retention.lean) exhibits the information cost for named withdrawals. Introduce a new collection operation only with semantics for those rights, including deletion and reuse.

## What survives composition, retry and release?

### A child may pass in isolation

An internal link can consume a child's work, block its successor on capacity or postpone delivery behind a wake. Preserve the child's assumptions about admissible callers, ordering, clocks, shared resources and fairness. Expose refusals, ordered work, completion conditions and correction rights. Check the parent discharges the assumptions before reusing a child guarantee. [Incer and colleagues](https://people.eecs.berkeley.edu/~sseshia/pubdir/nfm22.pdf) give a more general formal setting for composition and refinement. The existing [nested flow tests](../../tests/CLITests/Nested.lean) illustrate why carrying a local safety condition and transferring an eventuality are different obligations.

A small counterexample is an entry desk that always admits a pass holder in isolation. Under a shared seat limit a second holder can be blocked even though the same child code is in use. The [three-holder experiment](editions/) gives a five-attempt failure involving future pass sales. Pairwise testing of holders misses it. A useful next unit of reuse is an immediate safety guarantee under a named reservation assumption. Progress requires a separate environment argument. There is no general licence to lift a local temporal assertion to a parent.

### Retry identities are observable

[Stripe's API documentation](https://docs.stripe.com/api/idempotent_requests) illustrates why the retention period and payload matching policy are business-relevant when retrying an operation. Vowfox's journal semantics are its own. [Checkpoint experiments](assessment.md#what-must-survive-a-correction) distinguish histories with the same current credits by retrying one earlier ID. Deleting the ID at an arbitrary horizon would change an answer.

[The journal experiment](frontiers.py) changes who may correct a receipt in [printing.fox](../../docs/examples/printing.fox), updating the edited version's own examples as well. Both sources check successfully. We independently submit the same open, count, duplicate count and conflicting reuse of the count ID. The first four replies are identical. We then propose a correction to receipt `r` at revision two, once as the press and once as the desk, keeping the prefix fixed. Both permissions reverse. One of these two questions suffices for `ask` to distinguish the editions. This finite witness uses the same ID and issuer on each side.

For an exact comparison of standalone journals, first fix a common command identity, issuer, revision and target receipt. At each step distinguish a genuinely fresh ID, a replay with the same payload and reuse with altered content. A target that has been reversed may still have a retry obligation. Use the same renaming across both journals and preserve every identity that later work can mention. Generating fresh names independently on either side destroys this test. A finite symbolic pool alone gives no proof when the set of live distinctions grows without bound. Keep the existing journal continuation theorem under a fixed edition. Start cross-edition work with explicit shared histories and replayable differences.

### Release is a separate decision

[Camunda's timer migration example](https://docs.camunda.io/docs/components/concepts/process-instance-migration/) demonstrates that preserving a subscription can preserve an old deadline even after the definition changes. The [local timing experiments](editions/) compare preserving and changing the original expiry. The choice needs an owner.

A useful application boundary takes the authorised roster, the reviewed batch, the currently observed batch, the old and new editions, and a reviewed transformation. Start with the existing [roster checks](../../Fox/Migration/Rows.lean) and [preservation obligations](../../Fox/Migration/Population.lean). Reject missing or stale rows and prove the joint target conditions. Check old holders against future actions, including new sales. An initial compatibility check on every row independently misses resource contention. Produce one complete replacement or retain everything and return a concrete reason. Installation, clock authority, freshness and storage remain host responsibilities. No dual running of mixed editions is required. The shipped `migrate` interface still checks restricted renames.

## Is Fox adequate for a particular process?

Start with an independently reviewed catalogue of legal histories, actor choices, observations and obligations. Relate each possible real history to its saved representation. Require every permitted next move to have the intended response and a related successor. Check the reverse direction for actions the model introduces. If an actor may choose, compare sets of permitted outcomes and identify who resolves them. A deterministic implementation that always chooses one legal option may erase an owner's right. For each required eventuality state what the environment must eventually supply.

A practical refutation needs only two legal histories with the same available record and an allowed continuation requiring different answers. Examples above use a stale timer, deliberate error and withdrawn evidence. Either supply the missing observation, keep more history or have the owner change the obligation. No verification technique can decide between those remedies from the current specification alone. The result is a conditional adequacy argument for a named process. For an organisation of unrestricted complexity there is no such blanket result.

For larger numeric domains, [Veanes and Bjørner](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/psi2015.pdf) give relevant results on symbolic transducers. The immediate engineering step is narrower. Compute joint guard partitions on both policies, prove their union covers every input and prove that related successors and outputs are preserved throughout each cell. A representative amount is insufficient when the amount itself is copied to output. Equality of the symbolic output expressions over the entire cell is required. Extending this approach to multiple clocks, live identifiers and unbounded undo needs additional transfer arguments.

## How to measure readability

[Mendling, Strembeck and Recker](https://research.wu.ac.at/ws/portalfiles/portal/38073431/DSS12-factors.pdf) studied process comprehension through questions. A comparable Vowfox study should test prediction on held-out histories. There are no human results in this investigation.

Use the [reader pilot](reader-pilot.md) to prepare matched tasks for domain owners and engineers. Randomise the representation across independent scenarios, counterbalance their order and separate familiarity with formal notation from knowledge of the domain. Score decision, ordered work, remaining rights and confidence separately. A reviewer who correctly predicts the next decision may still miss a lost permission. Measure high-confidence errors, omissions and time separately. A comparison of generated text with the same model's predictions would measure agreement inside one system.

## Implementation order after this investigation

1. **Anchor agreement at live records.** Reuse the closed set checker from a reviewed set of initial frames. Keep the source, target, roster and preservation relation explicit. Use the old quote and three-seat examples as rejecting tests. Extend the public interface only after connecting the check to the existing whole-population decision.
2. **Make interviews less demanding.** Use replayed pairwise probes when possible, admit a small set of typed partial observations and return conflicts with provenance. Preserve independently confirmed obligations even if all candidates agree on every example.
3. **Extend exact comparison where evidence warrants it.** Start with shared symbolic numeric partitions and a restricted linked timer model. For standalone journals implement witness search before claiming any finite reduction. Keep unsupported cases inconclusive.
4. **Test usability and proof reuse independently.** Measure comprehension before adding syntax. Demonstrate one assumption-preserving substitution of a child with shared resources before extending the temporal fragment.

## Reproduction

Run from the repository root using its Lean toolchain, Z3 and Python 3.11 or later with assertions enabled.

```sh
lake build vowfox
lake env lean -DwarningAsError=true scientific-guide/uncertainty/ClosureTests.lean
python3 runtime/tests/comparison.py .lake/build/bin/vowfox
python3 scientific-guide/uncertainty/frontiers.py
bash scientific-guide/uncertainty/check.sh
```

The [comparison regressions](../../runtime/tests/comparison.py) use independently packed versions of each example to replay witnesses. The [case studies](frontiers.py) run local sources and synthetic inputs. They send no work externally. The full uncertainty script includes the case studies, memory checks and earlier migration experiments.

To certify the four written specifications separately, run the following in the same source checkout. Keep each resulting certificate with its input. These certificates do not certify a pair of editions or the prose descriptions.

```sh
set -e
out=$(mktemp -d)
for source in scientific-guide/uncertainty/cases/*.fox; do
  dir="$out/$(basename "$source" .fox)"
  mkdir -p "$dir"
  lake env .lake/build/bin/vowfox prove --out "$dir" "$source"
  lake env .lake/build/bin/vowfox verify "$source" "$dir"/*.lean
done
```
