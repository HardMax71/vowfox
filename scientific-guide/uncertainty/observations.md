# What must a change preserve?

31 December 2026. [Research note](preservation.pdf) · [LaTeX source](preservation.tex)

Baseline `69f7ae9`. The examples concern the information available to one decision. A complete answer includes any work already caused by expiry, even if the arriving request is refused.

Consider four questions a reviewer can ask.

| Question | Objects quantified over | Decisive evidence | Insufficient evidence |
| --- | --- | --- | --- |
| May this population move? | Every listed current and historical frame, every admitted future turn | Recoverability, validity, a step simulation and a successful whole-roster check | An inverse on today's rows |
| Could these observations have happened together? | One placement and order of all completed calls | A timed replay of the actual replies or stated projections | A feasible time for each pair |
| Would the observations hold regardless of scheduling? | Every placement and order allowed by the same data | Exhaustion without any contrary replay | A single successful replay |
| Can a participant decide using this record? | Each possible history of that participant, including its legal continuations | Common permissible outputs and a closed family of successor sets | Different tests passing under different hidden histories |

## Replacing a record

On the original executable, `migrate --review --map` for the [quote](../../docs/examples/rates/) returns exit 3. The 99,999 prices and two tiers already give 199,998 submissions. Even a single live quote for 100.00 fails the alphabet test. There is a second, independent cut in [conversion](../../Fox/CLI/Conversion.lean). Replace the constant 4 throughout the three [budget files](allocation/) by $N$. The possible records are the $N+1$ drafts, fresh and published. At 4 the baseline checks seven records. At 510 it stops at 513 even before the continuation search. At 10,000 a single field exceeds the cap. Raising the cap retains both growth problems, including the branching undo history.

An inverse is necessary for the agreed lossless representation change. It is insufficient for future equivalence. Put $F(u)=N-u$. A budget with $u$ units used becomes one with $F(u)$ available. The comparison $u+x\le N$ becomes $x\le F(u)$ and $F(u+x)=F(u)-x$. Publishing must send $N-F(u)=u$. Sending $F(u)$ instead keeps the conversion bijective and changes the instruction to planning. At $u=0$ it sends the entire allowance. A change to a timer, the order of work or the reversible flag also matters.

[Bidirectional transformations](https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf) study consistency between representations. [Mediator](https://arxiv.org/abs/1710.07660) uses relational invariants to compare programs over changed schemas. Here the reviewer supplies a map. Its graph gives the candidate relation. Use the same event on both sides, translate the old result and read the new route in old coordinates. Compare domains, uniqueness of the enabled arm, outputs, stage changes and delays. A mismatch in a sufficient syntactic test gives no negative proof. Preserve the finite check for guarded splits and for concrete paths that show a disagreement.

The existing [simulation](../../Fox/Migration/Simulation.lean) handles rejection, expiry before input, undo and arbitrary finite continuations. [FrameMap](../../Fox/Migration/FrameMap.lean) and [LiveLayout](../../Fox/CLI/LiveLayout.lean) already carry that result to the population gate. The missing part is the one-step check. Lean's integer normaliser via [Affine](../../Fox/Equivalence/Affine.lean) can compare signed differences of guard operands, even when the arithmetic was moved across the inequality. Substitution must cover every referenced state field. Otherwise a missing value can accidentally resolve in the old environment. Preserve the existing separation between typed decisions, encoding and the application's responsibility to install the complete replacement atomically.

### What the executable now checks

[Guard alignment](../../Fox/Equivalence/Aligned.lean) is a fallback. First keep any successful cell proof, including the bounds it used for outputs. Otherwise replace a candidate guard only after establishing its equality in Lean. [Coordinates](../../Fox/Migration/Coordinates.lean) distinguishes an old assignment from the event passed through it. [Transport](../../Fox/Migration/Transport.lean) compares the selected results, preserving multiplicity even when a route would fail to choose uniquely. [Representation](../../Fox/Migration/Representation.lean) checks an inverse proposal separately. The [live tests](../../runtime/tests/live_layout.py) exercise the gate with the mapped records.

| Experiment | Observation |
| --- | --- |
| Quote, 199,998 inputs | Two templates and two routes suffice. `100.00` remains a decimal and `Priority` becomes the value of `service`. |
| Allocation, 10,003 private records | Three templates and nine routes suffice. A draft at 9,999 used retains one available, plus 3,000 and 10,000 available in its undo stack. |
| Reversing the comparison or using a strict cut one unit higher | An initial test comparing like operators returned exit 3 for three equivalent rewrites of `units <= available`. Comparing signed differences at a common integer boundary proves all three. |
| Dropping the unit at 6,249 used | Twelve generic probes missed the unique immediate reservation difference. Substituting values from the actual mapped record yields 3,751. The original commits. The candidate refuses with `OverLimit`. |
| Same inverse, wrong publication | One call at the live root sends 1 rather than 9,999. No replacement is returned. |
| Changed reservation guard and a published case with a wide public alphabet | A global proof fails. Restricting the comparison to a closed set of live stages proves this roster safe. Including a draft in its undo stack blocks the argument. |
| Add a five-minute timer that reopens the budget | A reservation at age 300,001 ms reopens the draft on both sides, then commits only on the original. |
| Full draft, empty stack, wide inputs | The changed guard lies in a reachable stage. No immediate reservation distinguishes this record. The result remains inconclusive. |
| Each reservation has fixed size 5,001 | Finite closure from a draft at 5,001 used succeeds. At 4,999 used the full remaining allowance is available, so changing the inclusive limit loses a reservation. |

[Live stage closure](../../Fox/Migration/LiveStages.lean) starts with the union of current and undo stages across the roster and adds destinations of commits, including expiry. This discovery step is a conjecture. [Invariant checking](../../Fox/Equivalence/Invariant.lean) confirms closure in both programs, and verifies each starting frame against the restriction. The transport argument applies on those restricted programs. It would be unsound to ignore a target solely because a sampled call did not reach it. None of these checks allows the installation of a proper subset of the supplied roster.

### When a field becomes a stage

The [instalment process](instalments/) stores a review round $r\in\{1,2\}$ and a balance $u\in[0,10000]$. The new edition replaces the round with one of two stage names. With fresh and done, the old schema admits 20,004 records. Only two appear in the supplied roster.

1. Prove total, single-valued selection on the **old valid domain**. [Guarded.sound](../../Fox/Migration/Guarded.lean) translates each active branch into a commit of its proposed inverse. The resulting list must equal the singleton containing the source. Two identical outputs therefore still fail. A second check requires the declared destination fields and preserves each guard when target validity is conjoined. The same inverse is used across branches. [Guarded.noCollapse](../../Fox/Migration/Guarded.lean) follows by applying it to equal images.
2. Select a region for each observed frame. The first file needs $r=1$ whenever it is waiting. The appeal needs $r=2$. [Partition.acceptsRoot](../../Fox/Migration/Partition.lean) checks the current record and every undo record at admission. `Partition.verify` checks that the condition is inductive over source commits and establishes that the guarded map agrees with one template on the region. All calls are compared there, including domain membership, work, expiry and reversible flags. An injective correspondence between active stage names preserves the age reset test. A suggested region, or a proposed inverse, has no authority on its own.
3. [Restricting the machine](../../Fox/Migration/Restricted.lean) to records satisfying the condition gives two simulations. Forgetting the proof recovers the old execution. Applying the same guarded conversion used by the roster review gives the new one. [Partition.safe](../../Fox/Migration/Partition.lean) lifts these simulations to arbitrary turns and [FrameMap.continuation](../../Fox/Migration/FrameMap.lean) lifts turns to arbitrary finite continuations. `Partition.roundTrip` recovers the current and stacked records of an admitted frame.
4. A case may first visit several regions. [FrameMap.checkedPrefix](../../Fox/Migration/FrameMap.lean) checks a finite graph from the supplied frame. At a state with an independent proof for the same conversion, it may omit the outgoing edges. The relation is the union of the visited frames with the frames already known to be safe. Each explicit step stays in this union, and each proved region is closed. The finite prefix can contain cycles. The argument needs no assumption that a case eventually enters a proved region.

The [layout tests](../../runtime/tests/live_layout.py) and [branch tests](../../runtime/tests/branching.py) compare the following results.

| Experiment | Outcome |
| --- | --- |
| Earlier executable `2dd3e20`, two live cases | The 512-record private limit prevents a decision. |
| Symbolic recovery and explicit continuation search at `a823c99` | Five and four reachable frames require 54 and 42 transitions. A balance of 10,000 still exceeds the 512-state search. |
| Two inductive regions | The same conversion works with a balance of 10,000, including when the filing port admits 20,002 typed submissions. |
| A fresh case with two possible filings | Six explicit transitions on three frames suffice. Each waiting frame has its own continuation proof. A change to the second escalation yields a filing followed by a wake, with the wrong round in the work request. |
| A fresh case with 20,002 possible filings at `ad3525d` | A single region cannot cover both rounds. The filing inputs exceed the enumeration limit. The review is inconclusive. |
| Same roster with [comparison through the inverse](instalments/README.md) | Every new commit returns through its declared branch. The whole roster qualifies, even with 4,294,967,296 possible filings. |
| Add a contest that moves the initial review to appeal | The old process stays in the same stage. At age 300,000 ms the original wake is due in 1 ms and the new one in 300,001 ms. Both commit the same balance and request no work. The replay shows why recovery alone is insufficient. |

An alternative proof in [Guarded.agrees](../../Fox/Migration/Guarded.lean) identifies a common template on the valid domain. For example, the expression $10000-u$ may be written as $10000$ on the branch $u=0$. [Output comparison](../../Fox/Equivalence/Outputs.lean) uses signed equality of the two differences under a true cell fact. A disequality can eliminate a candidate. For instance, excluding 1 from the integer range 1 to 2 forces the remaining value 2. The same exclusion over 1 to 3 leaves two possibilities.

The partition procedure proposes one persistent guard per live source stage. It can miss a union of safe regions, a change requiring different images of the same stage inside one stack, or an invariant it cannot infer. Finite closure remains available when a branch changes. On a failed conversion proof a bounded search can exhibit a gap, overlap, collision or invalid target, including outside the roster. Failure to find one proves nothing. The host still has to supply the complete, current set of cases and install one replacement atomically.

## Finding a distinguishing history

A difference on a later invoice can constrain both an earlier quote and an intervening discount. [The consulting experiment](invoices/README.md) carries the two editions through a shared sequence of inputs, solves the resulting integer conditions and replays each proposed discrepancy. [The typed replay theorem](../../Fox/Migration/Distinguish.lean) rules out continuation safety from the supplied frame when the checker succeeds. The test starts at the saved age, including when a deadline was already missed. The same method recovers the 3,751-unit reservation after undo restores the earlier draft. An unsuccessful search leaves the proposal unresolved.

The [counted replay study](boundaries.md) extends the search for earlier inputs with repeated calls, including two adjacent runs with different increments. It also distinguishes a failure to find a difference from a proof that a running promise holds.

## A history has one timeline

[Herlihy and Wing](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf) ask whether each operation can take effect between invocation and response while respecting precedence. [Porcupine](https://github.com/anishathalye/porcupine) checks concrete histories against executable models. A [Knossos example](https://github.com/jepsen-io/knossos) illustrates why a crashed write cannot simply be discarded. Restrict a first checker to complete calls and a known starting point. An incomplete log can falsely implicate the policy. Equal recorded times permit both orders unless additional evidence fixes the order.

[Uncertain event conformance](https://arxiv.org/abs/2009.14452) bounds alignment costs. [Monitoring imprecise timestamps](https://people.inf.ethz.ch/basin/pubs/rv-imprecise14.pdf) studies when temporal conclusions survive uncertainty. [Distributed monitoring](https://arxiv.org/abs/2410.00465) also has to account for the relationship between local observations. Our question has two quantifiers and no edit cost. Count a history as possible only when the very same schedule explains all claims. To demonstrate ambiguity, replay a second admissible schedule under which at least one claim fails. Neither result assigns probabilities.

For one fixed order with a preceding reachable time in $[a,b]$, a required gap in $[c,d]$ and a call window $[l,h]$, the new reachable interval is
$$
[\max(l,a+c),\min(h,b+d)].
$$
Every integer inside it has a predecessor in $[a,b]\cap[t-d,t-c]$. If the first call lies in $[0,1]$ but its reply forces time 0, the call at 2 cannot have followed one tick later. Using the original first window makes this look possible.

[Exhaustive experiment](windows.py). Choose two call windows and two gap windows independently from the ten nonempty integral intervals in $[0,3]$. Check both orders. The recurrence and direct enumeration agree in all 20,000 ordered trials. Of 10,000 inputs, forgetting predecessor evidence changes zero possible orders to one in 692 and to two in 130. In another 420 it changes one to two. These counts describe the finite test family alone.

A reset may refer to a call several turns back. Instead of storing only the adjacent gap, keep constraints $t_i-t_j\le k$ on the whole history, with $t_0=0$. A call at age $a$ relative to origin $j$ has elapsed time $a+t_i-t_j$. Split at the first overdue millisecond and any required exact age. A change of stage moves the origin to $i$ and clears $a$. A same-stage retry can leave the old origin intact. Two observations with the same unknown offset 0 or 1 at times 0 and 10 have gap 10. Their marginal windows alone admit 9 and 11 too. A known gap constraint restores the lost fact. Unknown correlations remain an assumption.

[Verified timed automata](https://home.cit.tum.de/~wimmers/html-data/papers/TACAS_2018.pdf) and [UPPAAL semantics](https://docs.uppaal.org/language-reference/system-description/semantics/) provide reference points for time and priority. The repository has an integer [difference-bound matrix](../../Fox/Flow/Zone/Matrix.lean) and a [retiming theorem](../../Fox/Application/ClockWindow.lean) for the actual turn. Check extracted times against every bound. A negative diagonal proves a region empty. Failed witness extraction alone never does.

[Partitioning histories](https://arxiv.org/abs/1504.00204) needs an independence argument. A capacity limit, a FIFO crossing two desks or a shared deadline can invalidate partition by customer. [Component locality](../../Fox/Equivalence/Components.lean) already handles a particular class of untimed cascades, and [follow-up](../../Fox/Equivalence/Followup.lean) covers a pending timer comparison. Neither proves that an arbitrary observed log can be separated. Keep independent cases separate only where the model and the clock evidence allow it.

### Implementation and failure controls

[Evidence.compile_iff](../../Fox/Application/Evidence.lean) relates the compiled differences to the original nonnegative window and gap requirements. `Evidence.order_iff` justifies dropping a candidate head when a different window ends strictly before its earliest time. Touching windows still allow a tie.

[Placement](../../Fox/Application/Placement.lean) propagates lower bounds along sparse edges. It rechecks proposed assignments, including the snapshot at zero, or checks a walk of supplied edges back to its starting point with negative total bound. Summing that walk gives $0<0$. A failed proposal supplies neither conclusion. The coverage and stability lemmas justify splitting at zero, at expiry and around the observed age. On each region the frame, ordered answers, reset decision and match against the proposed age agree. A full ordinary wake hint is a function of that age and frame. Restricted observations exclude time-dependent fields.

The [suffix argument](../../Fox/Application/Schedules.lean) quantifies over complete permutations and joint valuations of arbitrary length. For either desired verdict, `all_iff` decomposes the universal statement into one obligation per ready head, feasible cell and chosen point. The `samples` theorem reduces this to one checked point per nonempty cell. It fixes the **next record** but leaves every admissible time in the suffix obligation. The `elapsed` lemma equates the next age with the previous returned age plus the inter-call gap. The `reuse` lemma transfers a completed obligation to a contained region.

[The command](../../Fox/CLI/History.lean) obtains a concrete schedule and searches for the opposite verdict. The [recursive traversal](../../Fox/Application/Exhaustion.lean) returns a proof of the universal property, a candidate counterexample or a reason to stop. [Certification](../../Fox/Application/Verdict.lean) checks the call permutation, time origin, all bounds, chronological order, explicit precedence and the replayed bit. A uniform result also needs a witness, excluding vacuous agreement. A mixed result needs one witness on each side.

[Verdict.exactlyElapsed](../../Fox/Application/Elapsed.lean) relates a matching or contrary replay to successive elapsed gaps. [History.classify_calls](../../Fox/CLI/History.lean) connects this result to the three classifications. On decoded input, a classification permits an outcome exactly when a schedule of the supplied rows meets their windows and links and has that outcome. Each successful name lookup produces a coordinate in the call array with that ID. The snapshot at zero cannot serve as a call.

A finite product combines independent cases by conjunction of their results. The [classification proof](../../Fox/Application/Verdict.lean) requires a nonempty set of possible outcomes even after combining cases. An impossible timeline cannot yield a vacuous claim of consistency. Cases sharing a lock, quota, actor decision or cross-case time constraint need a joint model. A stopped case suppresses the aggregate flags.

[The decoder](../../Fox/CLI/History/Input.lean) checks nested commit and rejection records and typed work requests. An absent request field is malformed. A well-formed list missing a real request contradicts the observation. The proof starts with decoded calls, clock evidence and the supplied acceptance predicates. Parsing JSON, extracting fields and claims, producing wire JSON, loading a policy and authenticating the log remain separate responsibilities. Every displayed schedule runs again from the original frame through the ordinary decision interface, including the suffix after the first disagreement.

The [configuration cache in algorithm 1](https://arxiv.org/pdf/1504.00204) suggests avoiding repeated work. For a history with timers, the consumed IDs and a sampled record are insufficient. Suppose $A$ and $B$ are wakes with windows $[0,1]$ and $[0,0]$, starting one tick before the last timely reading. A reply arrives one tick after $A$ and after $B$. In the order $AB$ the reply must be timely. In $BA$ both wakes can occur at zero too, yet $A$ could occur at one and force a late reply. These prefixes have equal earliest frames. Keeping only the earlier prefix loses a contrary schedule.

A cache hit requires the same remaining IDs, saved frame, clock origin and initial offset. The new region must lie within a previously proved one. Only small cases use dense closure to seek hits. On `2dd3e20` seven tied idle wakes took 896 region visits, with 315 continuations reused, and nine hit the 4,096-region budget.

The [clock test](../../tests/ProofTests/Observation.lean) independently enumerates two call windows and two gap intervals with endpoints in $\{0,1,2,3\}$. The first gap starts at the snapshot. All $10^4$ instances agree with direct placement. A separate stress case gives 256 idle calls at tick zero a link from each lower ID to each higher one. Scanning 32,640 links on repeated order checks exceeded 45 seconds locally. Building the index once brought the same run below 1.5 seconds, including process startup. The [regression test](../../runtime/tests/histories.py) reverses the order against the input array, making the last row the first admissible call. This took 4.65 seconds locally. This measurement concerns one fully ordered history. It says little about the cost of exploring competing orders.

Two sufficient tests remove other repeated work. If every possible next call preserves the position and matches on every cell of its own window, arbitrary interleavings preserve it. For a [block at one instant](../../Fox/Application/Simultaneous.lean), at each depth test every ID, even one that may already have occurred. If all fail the observation, the block fails. If all agree on a successor frame and age after matching their own claims, continue from that view. Trying extra IDs can only prevent this shortcut. Returning to the same view allows immediate success.

[Differential tests](../../runtime/tests/histories.py) check all 63 concrete schedules in the small timed examples against packed requests. They also cover tied receipts, an undo race and a trillion-millisecond window with and without a common difference constraint. The new checker settles 256 idle calls with flexible timestamps, 64 reservations at one instant that change the balance on every call, and 64 ordered reservations with uncertain times. Changing a single amount in a nine-reservation tie defeats the common successor argument and still exhausts 4,096 regions. The limits of 256 completed calls per case and 1,024 per independent batch are implementation limits.

A second [fixed-seed experiment](replay/placements.py) chooses a legal schedule first and then adds windows, optional links and partial or complete replies. It sometimes changes a claimed verdict. Direct enumeration of 633 legal schedules across 96 histories of two to four calls agrees with symbolic replay on 28 consistent, 46 ambiguous and 22 inconsistent histories. Both witnesses, whenever present, are checked against the packed decision. Run `python3 -B scientific-guide/uncertainty/replay/placements.py .lake/build/bin/vowfox` from the repository root. This experiment and the 63 schedules above use generated observations. The purchasing log below tests a weaker, independently stated order condition.

### Sensitivity on a public purchasing log

The [BPI Challenge 2019 log](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/) distinguishes several types of purchasing. As in the [original projection](replay/), take exactly one goods receipt $G$, one invoice entry $I$ and one clearance $C$, excluding receipt cancellations. Here we retain the seven ties as well. In both of their possible orders clearance is last. This leaves 168,187 of 251,734 items. We test an illustrative condition on three recorded events. The log does not give the executable's full replies, authorisation decisions or measured clock errors.

Assign every timestamp an independent closed interval of radius $r$. If clearance is later than the later receipt by more than $2r$, all placements permit clearance last. If earlier by more than $2r$, none do. Equality permits either order. The [script](replay/sensitivity.py) rereads the digest-checked XES. Run `python3 scientific-guide/uncertainty/replay/sensitivity.py "$XES"` and compare to [the aggregate](replay/sensitivity.json).

| Assumed radius | Every schedule | Some but not all | No schedule |
| --- | ---: | ---: | ---: |
| 0, 1 ms or 1 s | 168,170 | 0 | 17 |
| 1 min | 168,163 | 7 | 17 |
| 1 h | 168,044 | 126 | 17 |
| 1 day | 165,318 | 2,852 | 17 |

[A second calculation](replay/orders.py) uses the executable. For each of the six permutations place each successive call at the earliest time in its window consistent with the preceding call. This is feasible exactly when an ordered placement exists, since induction puts each greedy placement no later than its counterpart in any feasible schedule. Equal times allow either order. The procedure requires independent intervals. It would fail with a general upper bound on the gap between calls.

Group by the resulting **set of feasible orders**. This is sufficient here because the [illustrative policy](../../docs/examples/replay/invoices.fox) is untimed, carries no data and the hypothesis is that each event commits. We found [11 distinct sets](replay/orders.json) across the six assumptions. The executable replayed one representative per set. The Python script independently checked the returned orders, timestamp bounds and decisions against the hypothesis. Weighting by occurrence gave exactly the table above. At one day, 57 items admit all six orders. A further 34,595 admit either receipt order but force clearance last. The distinction between uncertainty about order and uncertainty about the decision matters.

All 17 contrary items survive even the one-day perturbation. If one offset applies to all three readings their order stays fixed at every radius. These are sensitivity scenarios, with no inference about the frequency of clock errors or actual violations.

As a separate check, [the same script](replay/orders.py) sends the first 341 qualifying projections at a one-day radius to the independent batch interface. The 1,023 calls yield 333 universal matches and 8 mixed cases. Direct enumeration checks each returned schedule and the aggregate is ambiguous. The test assumes independence of the projections for this experiment. It makes no claim that purchase lines share no operational dependencies.

## Memory and the class of processes

Suppose a desk sees a record $q$, retains a code $m$, and can act on a visible event $e$. Let $B(q,m)$ be a set of histories compatible with that information. A deterministic implementation requires all of the following.

1. Every admissible starting history is covered by a code the initialiser can choose using its information. If the initialiser cannot distinguish two histories, it needs one code covering both.
2. There is one permitted answer for the entire set, for each visible question. Refusal is an answer. Silence about a mandatory case is a gap.
3. For each visible event there is one next code. Every possible successor, paired with its next visible record and that same code, is covered. This includes any hidden choice of the environment. If the desk controls the choice, require a common authorised action and cover its possible consequences.

The [Lean criterion](Cover.lean) treats partial transitions, hidden choices by the environment, limited initial information and read-only events. It assumes total answer and update tables, even for unused entries. It proves existence using classical choice. The finite experiment constructs tables separately. Necessity follows by taking the reachable histories for each code. Conversely, choose the common answers and updates and use induction on observations. A finite cover with effectively available choices gives finite tables. The distinction between an arbitrary family of sets and an executable table matters on infinite domains. For a fixed deterministic future the [monograph criterion](../monograph/Retention.lean) uses residuals. When several outputs would be acceptable, the relevant sets can overlap. This is the closed-cover method of [Mealy machine reduction, definitions 6–7](https://arxiv.org/pdf/2206.10228), adapted to an already visible record and the participant's ability to initialise it. [MeMin](https://github.com/andreas-abel/MeMin) uses SAT for exact minimisation. [Partial-observation games](https://www.labri.fr/perso/igw/Papers/Tmp/igw-synthesis.pdf) address the further problem of choosing a strategy. Do not treat choices made by an external authority as choices of the desk.

Here are three distinguishing tests.

* Allowed replies $AB,BC,AC$ intersect pairwise. No reply works for all three.
* Let three situations $X,Y,Z$ require left, right, or either. A tick exchanges $X,Y$ and fixes $Z$. Two codes suffice, covering $XZ$ and $YZ$ and toggling after each tick. A partition into two fails because $Z$ would have to move with one of its neighbours while remaining fixed.
* Give the same situations the cycle $X\to Y\to Z\to X$. Now two codes suffice for a single question but three are needed online. Combining $Z$ with either neighbour eventually combines $X$ and $Y$.

[Exhaustive comparison](covers.py). Each situation admits one of three nonempty subsets of two outputs, with a tick that is absent or leads to one situation. Absence means the environment cannot supply that tick. If a business process must reject it explicitly, model that response. The initialiser here knows the situation. Enumerating all deterministic decoders and updates independently confirms the least closed cover for every one of $6+81+1728=1815$ labelled models.

| Minimum for one answer | Minimum online | Minimum with a fixed partition | Three-situation models |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 960 |
| 2 | 2 | 2 | 642 |
| 2 | 2 | 3 | 6 |
| 2 | 3 | 3 | 120 |

The [duty roster](rotation/duty.fox) implements the exchange example. A referral must go east, west, or to either team. Rotation exchanges the mandates and preserves flexibility. The chosen policy begins a flexible file in the east. Reading the initialisation, referrals and update table from the packed executable gives the four reachable pairs $(X,E),(Y,W),(Z,E),(Z,W)$. Each referral is legal and rotation preserves the relation. Changing the environment to the three-cycle breaks it. The two-code minimum counts only live business choices after opening. It excludes the distinguished fresh stage, time, identity and transport metadata. Both teams remain permissible in the flexible case, but the desk may choose one. If the **caller** must retain both options, the submitted choice becomes another input and the calculation changes.

### What persists at larger sizes?

The [rotation proof](Cover.lean) works for any nonempty team type $T$ and any update $r:T\to T$. A mandate names a team or is flexible. Reading a named mandate has only one possible answer, so the codes must admit an injection from $T$. One code per team suffices by allowing flexible files under every code and updating the code by $r$. If $r$ fixes no team, a fixed encoding of the flexible mandate cannot share a code with any named mandate. Rotation would force the same code to name both $t$ and $r(t)$. A fixed partition therefore needs one more code for any finite, fixed-point-free rotation.

The [countdown proof](Cover.lean) separates answering today from following a process online. An office learns the number of periods left on intake. After that it sees only ticks. At zero the ordinary desk must respond, at one a supervisor must respond, and earlier either response is allowed. A tick reduces the count by one, stopping at zero. For initial counts $0,\ldots,n$ with $n\ge1$, two codes answer the current question. Every online implementation needs $n+1$. If counts $i<j$ shared a code, after $j-1$ ticks the same updated code would have to serve both zero and one. Storing the count attains the bound. Taking all natural numbers as possible initial reports forces an injection from the naturals into memory. This gives an explicit limit on any **fixed finite** record. Supplying the current count on each request changes the observation model. The [filing study](../proofs/Tradeoff.lean) applies a related argument to a choice of enrollment protocol.

### Who writes the next record?

Suppose a panel decides an appeal, and the desk must record the ruling. In the first model the desk sees the updated file before it next acts. In an executable decision the desk itself may have to write that file. A single answer can pass the first test while the second task is impossible.

[Realisation](Realisation.lean) treats an ordinary, untimed call. Take $s=(q,m)$ and a relation $B(x,s)$ between a situation and a saved record. An edge $x\xrightarrow{e}y$ represents an external possibility which the desk cannot suppress. The set $A(x,e,y)$ specifies the permitted replies. A missing edge places the input outside the required domain. Include an edge requiring a refusal if a caller can actually submit it.

**Criterion.** There is a deterministic implementation with this private memory type exactly when such a relation satisfies three conditions.

1. For each initial report, one record covers all its possible situations.
2. Whenever $B(x,s)$, the first field of $s$ equals the visible record of $x$.
3. For each $s,e$ there is **one** result $d$ such that for every $x,y$ with $B(x,s)$ and $x\xrightarrow{e}y$,
   $$
   \pi(d)\in A(x,e,y),\qquad B(y,\operatorname{after}(s,d)).
   $$
   Projection removes only the private code from a commit. It keeps the ordered work and the full refusal reason. A refusal keeps $s$ unchanged.

For necessity take reachable pairs. A required edge forces the implementation to supply an answer. One such answer must serve all possible situations behind the record. For sufficiency choose a result in each cell and induct on the history. The proof uses the actual `Fox.Result.after` and `Simulation.answer`. The `event` lemma carries this table through `Runtime.turn` with no expiry or undo. The earlier [controller theorem](../proofs/Controller.lean) lets an action influence the successors. It cannot be used to eliminate an external verdict by choosing a convenient reply.

* With a single event “decided”, two different possible rulings require two distinct next public records. The lemma `oneRecord` rules this out for **any** private memory, even with no constraint on the reply. Include the ruling in the event and one private code suffices. The input must still come from the right authority.
* Suppose the first call must be refused as `Denied` and the second as `Escalate`. A refusal cannot retain an attempt bit in the case record. The `refusal` theorem excludes every private memory type. A trusted attempt number on the call or an explicit committed record of the attempt changes the problem. A host journal hidden from the decision cannot help.

For finite visible records, codes and inputs with expressible values, a chosen result per cell is a finite decision table. The construction needs an admissible initialisation, distinguishable guards for the cells, encodable request payloads and reasons, and a response for every required call. The routing example exercises those obligations for one actual source file. The theorem does not synthesise Fox source or validate an arbitrary parser. Time, stack operations and external choices that depend on the selected action require their own transition rules.

Related results answer different questions. [Register-bounded synthesis](https://arxiv.org/abs/2105.09978) has explicit restrictions on the data theory. [Workflow soundness](https://arxiv.org/abs/2201.05588) asks about reaching final configurations. [Interorganisational workflow inheritance](https://www.vdaalst.com/publications/p157.pdf) considers a global protocol and its participants. A positive result on any one of these axes does not establish the others.

In the [assessment case](cases/assessment.fox), replacing the evidence document while leaving the citation flag unchanged produces indistinguishable histories. If relevance changes the only permitted grade, no amount of extra storage of that flag helps. Ask who can attest to relevance and which revision the attestation covers. In the [clarification case](cases/clarification.fox), a generation distinguishes two timer deliveries, provided that the generation cannot be reused while a stale delivery is still possible. These conditions concern authority and available data. Neither can be supplied by a more powerful search.

## Reproducing the comparisons

From the repository root with the pinned Lean toolchain and Z3 available, run

```sh
lake build vowfox tests
lake env .lake/build/bin/tests observation
python3 -B runtime/tests/live_layout.py .lake/build/bin/vowfox
python3 -B runtime/tests/histories.py .lake/build/bin/vowfox
d=scientific-guide/uncertainty
python3 -B "$d/replay/placements.py" .lake/build/bin/vowfox
bash "$d/check.sh"
out=$(mktemp -d)
lake env .lake/build/bin/vowfox prove --out "$out" "$d/rotation/duty.fox"
lake env .lake/build/bin/vowfox verify "$d/rotation/duty.fox" "$out"/*.lean
```

The public purchasing study requires the [separately obtained XES](replay/). The repository stores aggregate counts. No purchase identifiers are needed to reproduce any of the synthetic controls.

## Reuse and scope

Checked against the pinned Lean and CSLib revision `96d264a`. CSLib's [consistency specification](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Distributed/Consistency/Specification.lean) includes session order, returns-before and incomplete operations. Its [simulation](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Foundations/Semantics/LTS/Simulation.lean) transports traces. Neither reads Fox replies. Lean's `List.cons_perm_iff_perm_erase` already gives the head-and-remainder argument for finite orders. `History.val_eq`, `subst_preserves_semantics` and `Cycle.suffix_independent` supply the substitution laws. The library comparison and small experiments require no new runtime dependency.

The executable now checks record maps and reports matching and contrary schedules. The two memory criteria are research results. Neither changes the application protocol. Database transactions, delivery, authentic observations, an inventory of live cases and clock quality remain external premises. No search can establish that a transcript captured every requirement.
