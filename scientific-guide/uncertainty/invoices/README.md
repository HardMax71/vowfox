# Which quote produces the wrong invoice?

A consulting firm allows a discount after a five-minute cooling period. [The current edition](before.fox) stores the quoted and net fees. [The candidate](candidate.fox) keeps the quote and stores how much of a 10,000-unit allowance is unused. The [conversion](map.fox) is reversible. Each policy meets its own written contracts. The candidate contains a deliberate exception in both the process and its invoice contract.

## Reproduce the discrepancy

From the repository root, with the pinned Lean toolchain and Z3 available, run the following commands. The review exits with code 1.

```sh
lake build vowfox
v=.lake/build/bin/vowfox
d=scientific-guide/uncertainty/invoices
"$v" migrate --review "$d/roster.json" --map "$d/map.fox" \
  "$d/before.fox" "$d/candidate.fox" --json
```

The exception concerns the unused allowance $u=10000-(q-d)$, where $q$ is the quote and $d$ the discount. It requires $u=2223$ and $q-u=6777$. Substituting these into the expression for the allowance gives a unique legal pair. Neither input value occurs in either source file.

| Call on London | Elapsed since prior call | Result |
| --- | ---: | --- |
| `Firm.Quote(units = 9000)` | 0 ms | Both accept the quote. |
| `wake` | 300,001 ms | Both leave the cooling period. |
| `Firm.Discount(units = 1223)` | 0 ms | One edition saves a net fee of 7,777. The other saves 2,223 unused. |
| `Firm.Invoice` | 0 ms | Both reach `Sent`. The first requests collection of 7,777. The candidate requests 9,000. |

The already settled case cannot make the discrepancy disappear. The result is `retained` for the entire [roster](roster.json). Each witness step supplies the shared event and two concrete requests and replies. The command performs no installation. A separately built executable from this checkout is required. The v0.5.0 release predates symbolic path search.

## Search and evidence

[The symbolic comparison](../../../Fox/Migration/Preimage.lean) pairs rules for the same public port in the two current stages. A slot identifies an input by its position and field name. The two editions share a slot. The quote and the discount both spell their field `units` but occupy different slots. An intervening wake also takes a position.

Let $P$ describe the preceding route choices. After substituting the current records, let $g,h$ be the two domains and guards, and $a,b$ their answers. A difference in the answers requires a joint solution of

$$
P \land g \land h \land (F(a) \ne b).
$$

$F$ converts only a committed private record. The comparison retains refusal reasons and all work in order, including repeated messages. On a guarded map the selected forward image must be unique. For a continuing pair the answers have to agree. The [paired search](../../../Fox/Migration/Paths.lean) carries their symbolic successors and accumulated conditions into the next level. It also checks reversible commits, stage changes and delays. Undo restores the supplied or subsequently saved records. Expiry is explored by waking at the first overdue millisecond or immediately if already overdue.

The [driver](../../../Fox/CLI/Counterexample.lean) submits the conditions in batches. The existing [solver adapter](../../../Fox/Check/Solver.lean) checks a supplied assignment by evaluating the formula in Lean. A model for a prefix determines feasibility only. The prefix retains expressions, so later constraints can still choose an earlier input.

There are two further checks before a symbolic discrepancy reaches the user.

1. [Typed replay](../../../Fox/Migration/Distinguish.lean) starts at the saved age, runs both decision machines and compares each mapped reply and successor. An earlier clock reading cannot be used to construct a witness. `Distinguish.refutes` proves that a successful replay contradicts `FrameMap.Safe` for the given frame and all ordinary inputs. [Proposition 3](../preservation.pdf#page=3) gives the argument.
2. [Wire replay](../../../Fox/CLI/LiveLayout.lean) encodes the word in public requests and runs both actual policies. Failed encoding or a matching replay cannot produce the diagnostic. [The independent tests](../../../runtime/tests/preimages.py) pack both sources and reconstruct each request from the preceding actual reply, the event and the elapsed time.

A solver error, missing reply or rejected assignment can deprive the search of a witness. None can supply a replacement. The proof concerns the typed comparison. Compilation, decoding, actual clock authority and installation remain separate obligations.

## Controls

Run both experiments with the same executable.

```sh
python3 -B "$d/sweep.py" "$v"
python3 -B runtime/tests/preimages.py "$v"
```

The [sweep](sweep.py) varies both invoice conditions on a three-by-three grid. For each pair it enumerates all quotes in 0 through 10,000, discards ones that fail the quote condition and checks all discounts through the surviving quote. Each variant has exactly one distinguishing pair. The symbolic review returned all nine pairs and amounts correctly. Each second trial fixed the saved quote one unit lower. All nine controls remained inconclusive without a witness. See the [recorded results](sweep.json).

The following comparisons used the same inputs on `d548bcf` and `e8512c4`, before the introduction of counted runs. The earlier executable stopped inconclusively in every row. The counts measure logical search work. A question can concern prefix feasibility or disagreement. A replay attempt can cover multiple calls.

| Experiment | Earlier attempts | Current attempts | Symbolic questions | Current evidence |
| --- | ---: | ---: | ---: | --- |
| [Refuse acceptance at 7,777](../instalments/manual.fox) | 63 | 64 | 36 | File 7,777, then accept |
| Consulting [from fresh](roster.json) | 21 | 22 | 14 | Four calls, different collection requests |
| [At the deadline](boundary.json) | 27 | 28 | 11 | Wait one millisecond, discount, invoice |
| [Existing undo stack](undo.json) | 9 | 10 | 12 | Undo, discount, invoice |
| Scaled filing, refusal at 7,777 | 60 | 61 | 151 | Five calls |
| Scaled filing, refusal at 7,774 | 60 | 61 | 253 | Eight calls |
| Scaled filing, refusal at 7,773 | 60 | 60 | 253 | Inconclusive, no replacement |

Additional controls start a case already 400,000 ms into the cooling period and check an immediate wake. Another supplies 513 identical settled cases followed by a fresh one. Sampling the first 512 rows missed the last case in an intermediate build. Sharing work across identical decoded frames, key tables and ages reduces this roster to two search roots. A stale saved value on a repeated row still blocks the entire review before search.

## What remains unresolved

The migration driver now allows one [counted run](../boundaries.md) within eight symbolic steps. It budgets at most 512 symbolic questions across the proposed paths and keeps the separate 512-attempt concrete replay cap. Conditions and saved field expressions use the history checker's 4,096-node bound. A busy level may consume the remaining questions. Distinct search roots are capped at 512, in roster order. The first returned trace need not be shortest. A search can miss a root or a different model of the same condition.

In the scaled experiment, filing $x$ stores $10x$ units. The smallest number of unit payments that can reach 7,773 is seven. The separate packed control files 778, pays seven times and requests acceptance. The ninth call distinguishes the editions. At `e8512c4` the search withheld approval without finding the trace. At `2b5d635` it found the seven payments in 315 questions including 62 for counted runs. The [new controls](../../../runtime/tests/acceleration.py) exercise a blocked payment, undo, a later expiry and the expansion limit.

This implementation targets recoverable ordinary layout changes whose public inputs exceed explicit enumeration. It explores synchronised decisions and explicit wakes. It does not explore every possible ordering of expiry and external work, reason about unknown external effects or prove the absence of a witness. Existing finite closure and positive simulation checks still decide eligibility independently.

## Prior work

[Farina, Chong and Gaboardi](https://arxiv.org/pdf/1711.08349) relate two executions on related symbolic inputs. Here input equality is required at every position while private records may have different shapes. [Felsing](https://dennis.felsing.org/rv/final-paper.pdf) considers regression verification between program versions and uses counterexamples to refine verification conditions. This experiment takes the conversion as given and asks for a disagreement from particular live records. [DART](https://www.cs.jhu.edu/~huang/cs624/spring21/readings/dart.pdf) uses execution information to generate inputs for alternative paths. We obtain the conditions from the decision rules and check the resulting inputs by concrete execution.
