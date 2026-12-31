# What must a change preserve?

31 December 2026. Baseline `69f7ae9`. The examples concern the information available to one decision. A complete answer includes any work already caused by expiry, even if the arriving request is refused.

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

## A history has one timeline

[Herlihy and Wing](https://www.cs.columbia.edu/~wing/publications/HerlihyWing90.pdf) ask whether each operation can take effect between invocation and response while respecting precedence. [Porcupine](https://github.com/anishathalye/porcupine) checks concrete histories against executable models. A [Knossos example](https://github.com/jepsen-io/knossos) illustrates why a crashed write cannot simply be discarded. Restrict a first checker to complete calls and a known starting point. An incomplete log can falsely implicate the policy. Equal recorded times permit both orders unless additional evidence fixes the order.

[Uncertain event conformance](https://arxiv.org/abs/2009.14452) bounds alignment costs. [Monitoring imprecise timestamps](https://people.inf.ethz.ch/basin/pubs/rv-imprecise14.pdf) studies when temporal conclusions survive uncertainty. [Distributed monitoring](https://arxiv.org/abs/2410.00465) also has to account for the relationship between local observations. Our question has two quantifiers and no edit cost. Count a history as possible only when the very same schedule explains all claims. To demonstrate ambiguity, replay a second admissible schedule under which at least one claim fails. Neither result assigns probabilities.

For one fixed order with a preceding time in $[a,b]$, a required gap in $[c,d]$ and a call window $[l,h]$, the new reachable interval is
$$
[\max(l,a+c),\min(h,b+d)].
$$
Every integer inside it has a predecessor in $[a,b]\cap[t-d,t-c]$. If the first call lies in $[0,1]$ but its reply forces time 0, the call at 2 cannot have followed one tick later. Using the original first window makes this look possible.

[Exhaustive experiment](windows.py). Choose two call windows and two gap windows independently from the ten nonempty integral intervals in $[0,3]$. Check both orders. The recurrence and direct enumeration agree in all 20,000 ordered trials. Of 10,000 inputs, forgetting predecessor evidence changes zero possible orders to one in 692 and to two in 130. In another 420 it changes one to two. These counts describe the finite test family alone.

A reset may refer to a call several turns back. Instead of storing only the adjacent gap, keep constraints $t_i-t_j\le k$ on the whole history, with $t_0=0$. A call at age $a$ relative to origin $j$ has elapsed time $a+t_i-t_j$. Split at the first overdue millisecond and any required exact age. A change of stage moves the origin to $i$ and clears $a$. A same-stage retry can leave the old origin intact. Two observations with the same unknown offset 0 or 1 at times 0 and 10 have gap 10. Their marginal windows alone admit 9 and 11 too. A known gap constraint restores the lost fact. Unknown correlations remain an assumption.

[Verified timed automata](https://home.cit.tum.de/~wimmers/html-data/papers/TACAS_2018.pdf) and [UPPAAL semantics](https://docs.uppaal.org/language-reference/system-description/semantics/) provide reference points for time and priority. The repository has an integer [difference-bound matrix](../../Fox/Flow/Zone/Matrix.lean) and a [retiming theorem](../../Fox/Application/ClockWindow.lean) for the actual turn. Check extracted times against every bound. A negative diagonal proves a region empty. Failed witness extraction alone never does.

[Partitioning histories](https://arxiv.org/abs/1504.00204) needs an independence argument. A capacity limit, a FIFO crossing two desks or a shared deadline can invalidate partition by customer. [Component locality](../../Fox/Equivalence/Components.lean) already handles a particular class of untimed cascades, and [follow-up](../../Fox/Equivalence/Followup.lean) covers a pending timer comparison. Neither proves that an arbitrary observed log can be separated. Keep independent cases separate only where the model and the clock evidence allow it.

### Sensitivity on a public purchasing log

The [BPI Challenge 2019 log](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/) distinguishes several types of purchasing. As in the [original projection](replay/), take exactly one goods receipt $G$, one invoice entry $I$ and one clearance $C$, excluding receipt cancellations. Here we retain the seven ties as well. In both of their possible orders clearance is last. This leaves 168,187 of 251,734 items. We test an illustrative condition on three recorded events. The log does not give the executable's full replies, authorisation decisions or measured clock errors.

Assign every timestamp an independent closed interval of radius $r$. If clearance is later than the later receipt by more than $2r$, all placements permit clearance last. If earlier by more than $2r$, none do. Equality permits either order. The [script](replay/sensitivity.py) rereads the digest-checked XES. Run `python3 scientific-guide/uncertainty/replay/sensitivity.py "$XES"` and compare to [the aggregate](replay/sensitivity.json).

| Assumed radius | Every schedule | Some but not all | No schedule |
| --- | ---: | ---: | ---: |
| 0, 1 ms or 1 s | 168,170 | 0 | 17 |
| 1 min | 168,163 | 7 | 17 |
| 1 h | 168,044 | 126 | 17 |
| 1 day | 165,318 | 2,852 | 17 |

All 17 contrary items survive even the one-day perturbation. If one offset applies to all three readings their order stays fixed at every radius. These are sensitivity scenarios, with no inference about the frequency of clock errors or actual violations.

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

Encoding the membership sets as states, questions as typed inputs and common actions as replies yields a finite decision table when the answers and updates are finite and expressible. This gives a test for a proposed interface. It does not show that the grammar can render every arbitrary mathematical function. [Register-bounded synthesis](https://arxiv.org/abs/2105.09978) has explicit restrictions on the data theory. [Workflow soundness](https://arxiv.org/abs/2201.05588) asks about reaching final configurations. [Interorganisational workflow inheritance](https://www.vdaalst.com/publications/p157.pdf) considers a global protocol and its participants. A positive result on any one of these axes does not establish the others.

In the [assessment case](cases/assessment.fox), replacing the evidence document while leaving the citation flag unchanged produces indistinguishable histories. If relevance changes the only permitted grade, no amount of extra storage of that flag helps. Ask who can attest to relevance and which revision the attestation covers. In the [clarification case](cases/clarification.fox), a generation distinguishes two timer deliveries, provided that the generation cannot be reused while a stale delivery is still possible. These conditions concern authority and available data. Neither can be supplied by a more powerful search.

## Reuse and scope

Checked against the pinned Lean and CSLib revision `96d264a`. CSLib's [consistency specification](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Computability/Distributed/Consistency/Specification.lean) includes session order, returns-before and incomplete operations. Its [simulation](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/Cslib/Foundations/Semantics/LTS/Simulation.lean) transports traces. Neither reads Fox replies. Lean's `List.cons_perm_iff_perm_erase` already gives the head-and-remainder argument for finite orders. `History.val_eq`, `subst_preserves_semantics` and `Cycle.suffix_independent` supply the substitution laws. The library comparison and small experiments require no new runtime dependency.

The implementation priorities are to discharge a representation change by checking the supplied map, to exhibit both outcomes of uncertain schedules with the same evaluator, and to formalise what the memory experiment actually measures. Database transactions, delivery, authentic observations, an inventory of live cases and clock quality remain external premises. No search can establish that a transcript captured every requirement.
