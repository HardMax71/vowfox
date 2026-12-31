# Information and Decisions in Business Processes

[Max Azatian](mailto:max.azatian@gmail.com)

[Monograph](monograph.pdf) | [LaTeX source](monograph.tex) | [Current checks](checks.txt)

When two cases look alike but require different decisions, what information is missing? The first ten chapters study this question without assuming a particular language or implementation. The examples include print production, billing, inspection, a theatre waiting list, records administration and library circulation. They are illustrative policies. The main arguments use elementary set theory, induction and familiarity with programs that maintain state. The preface identifies the additional background for the complexity and undecidability arguments.

## Reading guide

The List of Tables on page vi indexes all thirteen tables. The [reading guide](reading.tex) on page viii links twenty-three questions to numbered results and their proofs. The [list of symbols](symbols.tex) is on page ix.

| Chapters | Question | Source |
| --- | --- | --- |
| 1 to 3 | Who chooses, which histories must be distinguished and what must the next participant know? | [Requirements and information](foundations.tex) |
| 4 | When do local obligations imply agreement on every prescribed history? | [From one step to every history](semantics.tex) |
| 5 | What can an experiment identify on one copy, and how much of a resource must it consume? | [What can be learned from replies?](monitor.tex) |
| 6 | How do opening rules and observable fields affect the number of records? | [Representing the state of a process](programs.tex) |
| 7 | When does a timer guarantee progress? | [Time and progress](limits.tex) |
| 8 | What must children and outside services report? | [Decisions across offices](limits.tex) |
| 9 | When can several participants choose compatible replies on their own? | [Joint decisions](distributed.tex) |
| 10 | Can every old case be transferred, and what must be kept in advance? | [Changing the rules](migration.tex) |
| 11 | How do rules, contracts and the surrounding application divide responsibility? | [Implementing the rules in Vowfox](implementation.tex) |
| Appendix A | Which finite instances have been checked independently? | [Finite experiments](evidence.tex) |

Part 4 consists of Chapter 11. It introduces Vowfox v0.2.0 and applies the theory to approvals, correction methods, a pausable deadline, escalation and circulation. The version and source revision are given at first use. All necessary definitions and arguments appear in the book.

The discussion of [observed histories](choices.tex) and [joint budgets](budgets.tex) belongs to Chapter 2. Chapter 4 covers [composition and independent actions](composition.tex). Chapter 6 covers [guards and unbounded data](data.tex). Chapter 8 treats [anonymous reports](population.tex) and [outside information](assistance.tex). Chapter 9 studies [joint decisions under private observations](distributed.tex). The [comparative experiments](census.tex) form the first part of Appendix A.

## Source files

Chapter 11 links to the [Vowfox v0.2.0 source](https://github.com/HardMax71/vowfox/tree/b4db920fed6efdab995425366ae2d8ff35c3eba3). The seven programs used in the proof study are in the companion archive. They cover [invoice approvals](../lab/invoice/approval.fox), [correction methods](../expressibility/lab/vat/correction.fox), [escalation](../expressibility/lab/timer/escalation.fox) and [library circulation](catalogue/loans.fox). Table 11.1 compares the [generated table](../expressibility/lab/clock.fox), the [recovered counter](../expressibility/lab/inferred.fox) and the [handwritten counter](../expressibility/lab/compact/clock.fox) for the same deadline policy.

The PDF contains all seven complete files as attachments. The two versions of `clock.fox` are named `clock-compact.fox` and `clock-flat.fox` in the PDF. If your viewer hides attachments, use the archive or run `pdfdetach -saveall monograph.pdf` in a directory with no files of those names.

The last section uses the [Vowfox v0.5.0 release](https://github.com/HardMax71/vowfox/releases/tag/v0.5.0) for a separate experiment on invoice clearance. Its standard archive supplies three replay files under `examples/replay`. From the extracted release directory run

```sh
e=examples/replay
./vowfox replay --strict --json "$e/invoices.fox" "$e/invoices.json" "$e/invoices.jsonl"
```

Exit 1 is expected. The proposed rule disagrees with 17 of 168,180 line items. To reproduce the four weighted words, use Python 3.11 or later and the original [compressed purchasing log](https://icpmconference.org/2019/wp-content/uploads/sites/6/2019/01/log_IEEE.xes_.gz) from the [BPI Challenge 2019](https://icpmconference.org/2019/icpm-2019/contests-challenges/bpi-challenge-2019/). From this directory set `XES` to the downloaded file and `E` to the absolute path of the release's `examples/replay` directory. The script checks the file digest and compares its result with the release fixture.

```sh
python3 ../uncertainty/replay/purchasing.py "$XES" "$E/invoices.jsonl" |
  diff -u ../uncertainty/replay/purchasing.json -
```

## Machine proofs

Table 11.3 lists all 57 numbered results, with the scope of each machine proof. [Retained](Retained.lean) combines the two directions of the retained-word lemma. The two History files have different purposes. [History in the monograph](History.lean) concerns prior commitments. [History in the expressibility study](../expressibility/proofs/History.lean) concerns keys and histories. The age and path cost results are in [Time](../expressibility/proofs/Time.lean).

[Branch](../proofs/Branch.lean), [Interface](../proofs/Interface.lean) and [Tradeoff](../proofs/Tradeoff.lean) cover menu matching, joint budgets and recurring filings. [Splice](../lab/invoice/Splice.lean) and [Menu](../lab/invoice/Menu.lean) apply the handoff and choice arguments to invoice approvals.

[Realization](../expressibility/proofs/Realization.lean), [Composition](../expressibility/proofs/Composition.lean) and [Independence](../expressibility/proofs/Independence.lean) address the local and network results. Further proof files cover [opaque keys](../expressibility/proofs/History.lean), [anonymous reports](../expressibility/proofs/Population.lean), [private decisions](../expressibility/proofs/Distributed.lean) and [tilings](../expressibility/proofs/Tiling.lean). Chapter 11 distinguishes the checked lemmas from the arguments made on paper.

[Refinement](Refinement.lean) treats deterministic programs with prescribed replies. [ClockRefinement](ClockRefinement.lean) applies it to the [compact monitor](../expressibility/lab/compact/clock.fox) using [ClockModel](../expressibility/lab/compact/ClockModel.lean) and [ClockStudy](../expressibility/lab/compact/ClockStudy.lean). The [flat](../expressibility/lab/compact/FlatGround.lean) and [recovered](../expressibility/lab/inferred/InferredStudy.lean) versions are checked against the same monitor. One concrete computation in the flat certificate relies on native evaluation. [VatStudy](../expressibility/lab/vat/VatStudy.lean) checks the correction example, and [PhaseStudy](../expressibility/lab/timer/PhaseStudy.lean) gives the timed bound with its scheduling assumptions.

The monitor proofs use a twenty-day allowance. The text treats arbitrary durations. [Identification](Identification.lean) gives a decoder, lower bounds for a pair and for adaptive trees, and an injectivity result for exact handoffs. [OpenCase](OpenCase.lean) proves that identification forces expiry for all shorter allowances. [Released](Released.lean) transfers these results to the parsed monitor.

[Migration](Migration.lean) proves the intersection criterion and the notice example. [History](History.lean) relates the original fresh tag to past commitments. [ActiveMigration](ActiveMigration.lean) proves a criterion for adaptive experiments with a request bound. [Retention](Retention.lean) characterises which information can be kept for a future decision. [LoanStudy](catalogue/LoanStudy.lean) relates the [circulation program](catalogue/loans.fox) to a ledger with an unbounded count.

[PauseBudget](PauseBudget.lean) counts distinct paused ticks. [FixedEncoder](FixedEncoder.lean) uses [Joint](../uncertainty/Joint.lean) to check the threshold argument in [Chapter 10](deadline.tex). [FourDeadlines](FourDeadlines.lean) and [FiveDeadlines](FiveDeadlines.lean) check the small examples. The general size and lottery bounds are proved in the text.

## Licences

Max Azatian, *Information and Decisions in Business Processes*, version 1.1, 31 December 2026.
The text and figures, including their LaTeX source, are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
The [MIT licence](../vendor/LICENSE) covers Vowfox and the accompanying Lean proofs, scripts and example programs, including code reproduced in the book.

## Reproduction

The archive contains one PDF, its LaTeX source, the proof modules, source certificates, experiments and recorded results. Extract it without changing its directory structure. From its top level run `sha256sum -c SHA256SUMS`, then change into `monograph`.

Use Python 3.10 or later, Lean 4.37.1 on PATH, and the [Vowfox v0.2.0 proofs distribution](https://github.com/HardMax71/vowfox/releases/tag/v0.2.0) with its adjacent runtime. The binaries are external dependencies. The [Lean installation guide](https://lean-lang.org/install/) explains how to install Elan. The [lean-toolchain](../lean-toolchain) file selects Lean 4.37.1 when you run Lean through Elan from the extracted directory. Run `lean --version` there to check it. The [Lean 4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) also provides standalone binaries.

```sh
python3 -B check.py --cli /path/to/proofs/vowfox
python3 -B examples.py --cli /path/to/proofs/vowfox
python3 -B validation/replay.py --cli /path/to/proofs/vowfox
python3 -B studies.py --cli /path/to/proofs/vowfox
python3 -B validation/fixed_encoder.py
python3 -B validation/lottery_check.py
```

The first command verifies the compact monitor and circulation certificates in strict mode, reads the 618 monitor decisions and builds nineteen Lean modules in a clean temporary directory with warnings treated as errors. Add `--experiment-only` to skip the separate Lean build. The second runs two deliberately wrong copies of the decision table. The third compares eleven computations against their recorded outputs.

The fourth command checks the handoff and network results, the [manifest lower bound](../background/Parallel.lean), the finite comparisons and the additional source certificates. Without `--cli` it lists the release checks it skips. Use `python3 -B studies.py --python-only` for the finite experiments without the proof toolchain. Keep assertions enabled. None of the commands executes external work requested by a rule.

The last two commands independently enumerate 126 deterministic problems and compare 320 problems with shared draws against lower and upper bounds. Both use the Python standard library.

The [axiom audit](proof_audit.py) checks the output of `#print axioms` in the Lean files. It permits `propext`, `Classical.choice` and `Quot.sound`. Only `FlatGround.result` in `FlatGround.lean` may also use the named native evaluation axiom in the recorded run. The audit covers the declarations printed by those commands.

Build the PDF using pdfLaTeX with the AMS book class, AMS symbols, fvextra, longtable, TikZ, flafter, float, embedfile, hyperref and bookmark. Chapters and parts open on the next available page, with no blank facing pages. The recorded build used the following commands.

```sh
export SOURCE_DATE_EPOCH=1798675200
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error monograph.tex
done
```

The final section of [checks.txt](checks.txt) records separate checks of the PDF and its attachments. The six commands above reproduce the proof and experiment logs. They do not generate the PDF report.
