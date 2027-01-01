# Can a live case still choose its next stage?

An office stores the review round in the record `Waiting(round, left)`. The next edition gives each round its own stage. Case A has three units left in the first round and its deadline is one millisecond away. Case B has yet to file. The office must move both cases together. Approving A says little about what happens when B chooses an amount and a round tomorrow.

[Original policy](filing-1.fox) accepts either round and any integer amount from 0 to 10,000. [Candidate policy](filing-2.fox) chooses `Initial` or `Appeal`. The [map](split.fox) moves the balance and leaves `fresh` and `Done` alone. Run this from the repository root with Z3 available.

```sh
lake build vowfox
d=scientific-guide/uncertainty/instalments
v=.lake/build/bin/vowfox
"$v" migrate --review "$d/filing.json" --map "$d/split.fox" \
  "$d/filing-1.fox" "$d/filing-2.fox" --json
python3 -B "$d/filings.py" "$v"
python3 -B runtime/tests/branching.py "$v"
```

The migration command returns `eligible`. Both checks report `symbolic branches`. The replacement keeps A's age of 300,000 ms and B's fresh record. The review proposes one edition for the supplied roster. The host still has to establish that the roster is complete, protect the snapshot and install it atomically. The command installs nothing and issues no standalone certificate. [The population theorem](../../../Fox/CLI/LiveLayout.lean) connects a successful roster check and reissue to the complete set of reloadable rows, with a continuation proof for every case.

## Why the direction of comparison matters

At `ad3525d` the checker could prove that a case already in either round stayed there. With two possible filings it could also walk a finite graph until each destination had its own proof. With 20,002 filings it could do neither for B. Replaying that executable on the same [roster](filing.json) returned `inconclusive` after 30 attempts and withheld the entire replacement.

The useful asymmetry is that the forward map $F$ chooses a stage using the old data, while the inverse $G$ can read the round directly from the new stage name. The new comparison has four obligations.

1. [Check the conversion](../../../Fox/Migration/Guarded.lean) over the legal old records. Selection has to be unique, the destination legal and $G(F(x))=x$. Check the actual current and undo records too.
2. On the proposed set of new stages, [compare each port](../../../Fox/Migration/Ports.lean) in the old coordinates. Require $D(G(y),e)=G(D'(y,e))$. Here $G$ on an answer converts just the committed record. Undefined decisions, refusals and ordered work remain distinguishable. Check delays, expiry and reversibility as well.
3. For each new commit to $z$, [prove](../../../Fox/Migration/Branches.lean) that its destination stays within the set and that the declared clauses select exactly $[z]$ on $G(z)$. Otherwise a third stage, `Extra`, can also decode to round two. Every reverse comparison can succeed while the actual filing lands in `Extra` instead of `Appeal`.
4. [Check the clock reset](../../../Fox/Migration/Adjacent.lean) on each commit and every neighbouring pair in the current record and undo stack. A reversible commit saves one such pair. Undo removes one. Requiring agreement for arbitrary pairs of records would rule out the split merely because `Initial` and `Appeal` have the same old stage.

The resulting relation is closed under turns. In particular a late call can first trigger expiry and then make another decision on the resulting record. `Branches.safe` with `FrameMap.continuation` gives the comparison for arbitrary finite continuations. `Branches.recoverAfter` recovers the complete final frame after a successful run. [Proposition 2](../preservation.pdf#page=2) gives the argument. The Lean results concern decoded programs and frames. They assume the caller uses the checked policies, the specified time convention and the same inputs.

One arithmetic detail is essential. On the second arm the old program returns the event's round and the inverse returns 2. The guard says the round is between 1 and 2 and differs from 1. [The proof](../../../Fox/Equivalence/Relations.lean) considers one representative per relevant comparison region on that integer expression. The [controls](../../../tests/ProofTests/Branches.lean) show why increasing the upper bound to 3 or excluding a value of another field cannot force 2.

## How long can the payments take?

In [this review](call-gap.json) the office requires 1 ms between calls. Case A has 7,787 units left. Ten payments and acceptance use exactly ten gaps. Run the following in the same shell.

```sh
"$v" migrate --json --review "$d/call-gap.json" --map "$d/split.fox" "$d/filing-1.fox" "$d/manual.fox"
```

At 300,000 ms acceptance is still timely. The new policy refuses with `Manual` and both records stay on the original edition. Move A's age from 299,990 to 299,991 in both snapshots. The same calls would now put acceptance beyond the deadline. The reviewer returns `inconclusive`. The [timing experiment](../boundaries.md#how-much-time-can-a-run-consume) also tests a wake that has to wait longer than a payment.

## Evidence and limits

The [independent control](filings.py) packs both ordinary decisions and checks their full replies using a separate conversion written in Python. This deliberately enumerates the base filings for comparison after the symbolic decision. It plays no role in approval. See the [counts](filings.json).

| Experiment | Observation |
| --- | --- |
| All 20,002 filings, then every first overdue wake | 80,008 packed replies across the two editions, zero differences after conversion. |
| Raise the upper amount to 2,147,483,647 in both editions | 4,294,967,296 typed filings. The same four stages qualify symbolically. This family was never enumerated. |
| Keep amounts at 0 to 3 and add a public code with 10,001 values | The smaller private domain also qualifies when explicit public input search is unavailable. |
| Reopen a completed case in any of three rounds | All nine ordered pairs at both 300,000 and 300,001 ms agree. At the boundary the second filing is refused. One millisecond later the old round escalates first and the next filing commits in the same turn. |
| Address the appeal escalation to round one | Filing an appeal succeeds. Waking after 300,001 ms exposes the wrong work request. The test replays both requests against the packed decisions. |
| Send small appeals to an additional stage with the same inverse | The witness shows the wrong converted destination at the first filing. |
| Make a payment reversible | An undo within the same round qualifies. Restoring a different round changes the next wake from 1 to 300,001 ms and blocks both cases. |
| Change a saved value or age, or omit a case from the roster | No replacement. |
| Refuse `Accept` only when 7,777 units remain | At `d548bcf`, 63 attempts found no witness. The [new search](../invoices/README.md) solves for a filing of 7,777. On acceptance edition 1 commits and the [candidate](manual.fox) refuses. No replacement. |

The repeating example has its own [old process](cycle-1.fox), [new process](cycle-2.fox) and [map](cycle-map.fox). In a further local sweep we repeated the new stage and its contracts for 4, 6, 8, 12, 16, 24 and 32 rounds. Each review qualified. This tests increasing numbers of alternatives for one integer field. Independent guards over many fields can require many more combinations.

The checker proposes one inverse template per new stage. A value hidden behind a more complicated predicate may defeat synthesis. An unreachable edge can also defeat the sufficient conditions. A failed proof beyond the finite input limit leaves at most 512 attempted paths for finding a difference. For a later disagreement, the checker now carries the guard back through earlier commits. The [scaled experiment](../../../runtime/tests/preimages.py) forces a filing of 778 and several payments. The direct search finds a difference on call eight. [Counting payments](../boundaries.md) also finds the ninth call and replays up to 512 calls. A supplied 513th call can still distinguish the policies.

## Relation to earlier work

[Veanes, Molnar and Livshits](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/MSR-TR-2011-32.pdf) study transducers whose guards and outputs operate over large input alphabets. Here the saved records, clocks and undo stack require additional invariants. The [Rodin handbook on refinement](https://www.csa.iisc.ac.in/~deepakd/fmse-2024/refinement/rodin-doc.pdf#page=134) separates matching actions from reasoning about their guards. This review also preserves refusals and undefined decisions, so disabling an old action can itself be a failure.

The two composition checks echo the round-trip laws of [Foster and colleagues](https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf#page=6). Here both conversions take a single record and the reverse composition need hold only for admitted or reached targets. For comparison, [UPPAAL's transition semantics](https://docs.uppaal.org/language-reference/system-description/semantics/) make time and updates explicit. The clock tested here has a narrower contract. Its age resets on a stage change, including one caused by undo.
