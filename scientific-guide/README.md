# Information and Decisions in Business Processes

Max Azatian, version 1.1, 31 December 2026

[Read the book](monograph/monograph.pdf) | [Download the complete study](https://github.com/HardMax71/vowfox/releases/download/monograph-v1.1/monograph.zip) | [Reproduce the results](monograph/README.md#reproduction)

When two cases look identical to a decision maker but require different answers, what must the system remember? The first ten chapters study how the answer changes with the information available, who chooses the outcome, the passage of time and a change of policy. Chapter 11 applies the results to Vowfox v0.2.0. Table 11.3 identifies which results have general proofs in Lean, which have been checked for particular cases and which are proved on paper.

Version 1.1 corrects the condition for attaining the delay bound when pauses overlap. Chapter 10 studies how many copies an examiner needs and how to store a clock reading before an interview. Chapter 11 adds an [invoice replay](uncertainty/replay/) with Vowfox v0.5.0. The earlier proof study still uses v0.2.0.

The separate [follow-up study](uncertainty/) treats clock disagreement, bounded error and learning a rule from answers. It includes a [PDF](uncertainty/uncertainty.pdf), proofs, experiments and an [assessment of the current implementation](uncertainty/assessment.md). The versioned [1.0 archive](https://github.com/HardMax71/vowfox/releases/tag/monograph-v1.0) preserves the original study.

The [archive](monograph.zip) includes the PDF, LaTeX source, Lean proofs, example programs, experiments and [recorded checks](monograph/checks.txt). The [reading guide](monograph/README.md#reading-guide) links each chapter to its source. The [Vowfox v0.2.0 release](https://github.com/HardMax71/vowfox/releases/tag/v0.2.0) supplies the proof tools separately.

The text and figures, including their LaTeX source, are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [MIT licence](vendor/LICENSE) covers Vowfox, the Lean proofs, scripts and example programs.
