# Which representations make the proof longer?

The baseline for this audit is Vowfox `09474f2` with Lean 4.37.1. The [implementation](#implementation) combines selected changes from three independent experiments. The measurements and code excerpts in the trial sections describe those experiments.

**Start with the data a proof receives.** A progress proof needs to know which drivers are available and which counters decrease. In the baseline, several proofs recover these facts from a Boolean and a list of queries. One experiment moves this work to the point where evidence is accepted. Another removes six comparison theorems but adds work in eight files. Counting deleted theorems would rank these changes in the wrong order.

## Implementation

**Expression operators.** [The follow-up study](expression-elaboration.md) moves operator spelling to the syntax and printing boundaries. Lean decides the same proposition used in the guard semantics. This removes six literal comparison lemmas. The broader change to environment lookup remains experimental.

**Journal equality.** [Population](../../Fox/Migration/Population.lean) supplies the sole global `DecidableEq Journal.Book` instance. [Review](../../Fox/Migration/Review.lean) takes the instance as a parameter. [Reissue](../../Fox/Migration/Reissue.lean) gives it a local name because Lean records the old name in the type of `Reissue.complete` through `Rows.install`. Deriving equality on the record itself produced five CI findings. The local name preserves the contract without a second comparison. The [reissue test](../../tests/ProofTests/Reissue.lean) holds the visible state fixed and varies the accepted commands and credits separately.

**Decision execution.** [Prepared](../../Fox/Application/Prepared.lean) defines the row, finds the first matching key and selects a rule only when exactly one is enabled. `Prepared.execute` relates this procedure to the reference decision. For the indexed machine the remaining proof step is `rw [run,lookup,execute]`. [Migration](../../Fox/Migration/RouteMap.lean) uses the same equation to prove that an injective rename preserves the lookup and selected result. The [tests](../../tests/ProofTests/Prepared.lean) include a disabled first duplicate followed by a valid row. Selecting the second row would incorrectly authorise a commit. The tests also check that the structural migration test accepts a rename and rejects changes to order, undo flags and rule locations.

**Progress.** [Induction](../../Fox/History/Cycle/Induction.lean) calls [`Cycle.Proof.ofChecks`](../../Fox/History/Cycle/Ranking.lean) with the response check, preservation proofs and satisfied queries. Each region carries its static conditions together with availability and descent. The [response proof](../../Fox/History/Cycle/Response.lean) can now ask for the relevant facts directly.

```lean
have check := ok.drivers (known seen) d
have region := ok.region hg
have cert := region.ready _ (inside k hk)
```

In the ranking argument `(ok.region hg).descent ranked a ha inside` supplies the decrease query for the particular internal commit. The membership, rank and input hypotheses still have to be proved. The change concerns proof terms. The checker emits the same obligations.

### Updating Lean callers

| Earlier use | Current use |
|---|---|
| `Fox.Decision.Rounding` or `Fox.Equivalence.Fractions` | Import `Fox.Decision.Operator` for the operators and `Fox.Certificate.Simplify` for integer solver equations. For arithmetic use Mathlib’s rational numbers, floor, ceiling and `round` directly. |
| Equality imported indirectly through `Fox.Equivalence.Bound` | Import `Fox.Migration.Population` or take `[DecidableEq Journal.Book]` as a parameter. |
| `Migration.RouteMap.Row`, `project`, `select`, `execute`, `reverse_flag` | Use the corresponding `Prepared` declarations with `Entry` as the row. `Prepared.findEntry` takes the projected list. `Program.route_toOption` connects the diagnostic lookup to list search. |
| `Cycle.Proof` constructed as a triple, `Cycle.start ok`, `Cycle.local_ok ok` | Use `Cycle.Proof.ofChecks`, `ok.start`, `ok.region`. Preserve the input queries separately if you need to inspect their syntax. |
| `History.flat_ok` and `History.field_evaluate` | Rewrite with `Extension.all_flatMap` and `Extension.read_evaluated`. For one list lookup, use `List.forall_mem_flatMap.mp`. |
| `History.Cycle.fired` | Use `History.fired`. It replaces the scheduler's private `dispatch` too. It maps `"timers"` to `"after"` and leaves event names unchanged. |
| `History.field`, `History.commits`, `Portable.bind_ok` | These names resolve through exports of `Extension.field`, `VC.commits` and `Check.bind_ok`. Code that inspects declaration identities must use the defining names. The continuation argument to `bind_ok` is now named `f`. |
| `Expr.op "<=" x y`, `Expr.op "+" x y`, `Expr.op "round_down" x d` | Use `.op (.cmp .le) x y`, `.op .add x y` and `.op (.round .down) x d`. Read source comparisons with `Core.Comparison.read`. |
| `Proof.Normalize.holdsEq`, `holdsNe`, `holdsLt`, `holdsLe`, `holdsGt`, `holdsGe` | Use `simp` or include `Core.Comparison.correct, Core.Comparison.denote` in a restricted simplification list. Regenerate certificates that encode old expression constructors. |

### Verification before the typed comparison study

The strict [CI comparison](../../.github/workflows/proofs.yml) passed for all 550 existing public declarations in its 18 selected modules. Lean's kernel replay passed. The duplicate instance and instance diamond disappeared. The duplicate definition check reports five pairs, down from eight. All 72 proof suites, 171 CLI cases and 28 runtime suites passed. The 25 MCP cases ran separately outside the sandbox with offline dependencies.

I also elaborated the old history and ranking definitions under a separate namespace alongside the current ranking source. Both versions used the unchanged region type and private closure function. Lean accepted `rfl` for equality of the functions `sameKey`, `Different`, `driver`, `regions`, `response` and `checks`. In particular, changing how the progress proof consumes queries preserved the list and its order for every input.

**The wider declaration compatibility check fails.** Comparing every edited library module with `09474f2` under the same policy gives 40 removed declarations, 28 type changes, 20 changes to definition bodies and one move between modules. These 89 findings include generated eliminators and projections, multiple findings about a single declaration and changes to referenced names. For example, `History.field` still resolves in source but no longer has a separate body.

The exporter reported ambiguous ownership of `Except.toOption.eq_1` on both revisions. I compared `Fox.Equivalence.Invariant` separately and the other 22 modules together. Both runs completed with all axiom sets available.

The [runtime comparison](../../runtime/tests/compare.py) found no differences over 60 plans with 1,450 case steps, 5,681 accepted inputs and 11,687 malformed or invalid inputs. Using the old executable and its own proof library, I generated a [countdown](../../docs/examples/countdown.fox) application and proof. The new executable recovered the original source byte for byte with `extract --original`. Its regenerated application and proof also matched byte for byte. This checks one saved artifact. Rebuild downstream Lean modules against the new definitions.

## What was measured

The baseline has 391 tracked Lean files. The audit covered all 259 library modules, including the playground as a separate entry point. Of these, 193 contain source theorems. Joining Lean's source locations to LeanProofAudit's elaborated declarations identified **1,392 theorems**, 1,012 public and 380 private. Their reported axiom sets contain at most `propext`, `Quot.sound` and `Classical.choice`. The axiom names alone say nothing about whether a statement expresses the right requirement.

| Library area | Modules | Theorems | What creates the proof obligation |
|---|---:|---:|---|
| Syntax, decision, semantics | 23 | 105 | Resolving names and types, lowering guards, preserving the selected branch |
| Application, timed | 22 | 70 | Indexing, frames, batches, elapsed time and observable outcomes |
| Extension, ExtensionProof, history | 21 | 142 | Projecting local queries into evidence about all histories |
| Flow | 50 | 442 | Population projections, enabled batches, clock regions, graph evidence |
| Equivalence | 27 | 232 | Showing which observations a smaller state or alphabet preserves |
| Migration | 42 | 203 | Transporting live records, obligations, saved frames and future decisions |
| CLI, portable, recorded | 58 | 192 | Parsing, exact replies, key identity, checkpoint and replay guarantees |
| Certificate, check, cases, inquiry | 16 | 6 | Generating and inspecting evidence, including Lean emitted as text |

The 48 test files, 83 research files and one host example were searched separately for dependencies. This is a library-wide structural audit with focused proof review. The count excludes historical studies, test assertions, Lean-generated auxiliary declarations and proofs embedded in strings. A source scan found 1,439 apparent theorem declarations in the library. All 47 extra matches are in emitted code, 45 in [certificate generation](../../Fox/Certificate/Generate.lean) and two in the flow emitters. Six research files already contain generated uses of `AllSatisfied.cons` or `nil`.

The review used three different questions.

1. Does a statement already exist? The existing `lean-linter` duplicate and symmetric checks found zero independently proved duplicates. Comparing the serialized types of all 1,392 source theorems with binder names erased found **one pair**, `Check.bind_ok` and `Portable.bind_ok`. The second calls the first. This comparison retains constants, binder kinds and argument order. It does not unfold definitions or decide mathematical equivalence.
2. Do two types carry the same data? Among 273 constructor declarations ending in `.mk`, 272 had at least two parameters. Comparing the ordered parameter names, elaborated types and binder kinds, ignoring the result type, gave **one pair**, `Prepared.Entry` and `Migration.RouteMap.Row`. Ignoring parameter names too gave seven groups, including a placement origin and an interval. Their uses disagree. Matching shapes are leads to investigate.
3. What work would callers have to do after a deletion? Of the 1,392 source ranges, 196 span at most three lines. Lean's identifier references show no explicit library caller for 215 theorems. References can miss simplification, instance synthesis, macros, compiler attributes, generated code and external callers. The audit also inspected public proof terms with Lean's `#print` and reviewed 47 short candidates individually. Neither source length nor caller count is a deletion rule.

## Three independent trials

| Change | Files | Added / removed lines | Result |
|---|---:|---:|---|
| One decision row shared by preparation and migration | 2 | 60 / 78 | Prefer one row and one proof of selection. Preserve an existing name where possible. |
| Decode progress evidence once, share field and commit operations, consolidate journal equality | 11 | 47 / 50 | Prefer named progress facts. Split the changes before adoption. |
| Make comparison symbols transparent, remove six literal rules, export the common bind lemma | 11 | 30 / 41 | Take the bind change separately. The comparison change spreads normalization into callers. |

Each trial built `Fox`, `tests` and `vowfox`, and passed `lake env leanchecker Fox`. These counts measure source churn. They establish no throughput or build-time improvement.

### Share the decision row

[Preparation](../../Fox/Application/Prepared.lean) indexes routes for repeated execution. [Migration](../../Fox/Migration/RouteMap.lean) compares them under state renaming. Both project the same five fields in the same order. Both recover the domain check, singleton filter and answer evaluation of [`decideStep`](../../Fox/Decision/Replay.lean).

The trial keeps `decideStep` as the reference. It shares the projection, selection function, lookup correspondence, execution equation and undo flag. The index proof has one job left. It shows that indexing a list of rows returns the same first matching row as a list search. The prepared decision proof then reduces to

```lean
change _ = m.runtime.run s e
rw [run, lookup, find, execute]
```

This retains an independent argument for the hash map and another for migration under an injective rename. Both use a common theorem about a single selected row. The original CLI keeps its diagnostics. The machine already observes only `Except.toOption`.

Eight executable probes distinguish a missing key, invalid domain, zero enabled arms, two identical enabled arms, explicit refusal, commit, duplicate keys and a disabled first duplicate. In particular a refusal is a successful answer. A failed first match cannot fall through to a later duplicate. `Prepared.correct` still proves equality of the whole machine, including the delay and undo observations.

All 71 discovered Lean suites passed on this trial. The existing [comparison harness](../../runtime/tests/compare.py) reported 60 plans, 1,450 case steps, 5,681 accepted and 11,687 malformed or invalid inputs with zero differences. Twelve plans were flow or journal startup checks. The per-step comparison concerns ordinary decisions and normalizes diagnostic descriptions on invalid requests. It does not establish byte identity of every error or equivalence of arbitrary external clients.

**Adoption risk.** The experiment moves both names to `Prepared.Row` and uses Lean exports. Source resolution succeeds for the repository but declarations change identity. Prefer retaining one of the two existing types and moving its shared operations to a dependency both clients can import. Keep route order and line metadata in this change. A later proposal to discard either needs a separate argument about diagnostics and migration acceptance.

### Give progress proofs the facts they need

The [cycle checker](../../Fox/History/Cycle/Ranking.lean) creates a Boolean for the static conditions and concatenates checks for drivers and regions. The old proof reads the following expressions in different theorems.

```lean
(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
  (Bool.and_eq_true_iff.mp ok.static).1).1).1
flat_ok (AllSatisfied.append.mp ok.dynamic).2 hg
```

The trial unpacks the checks once in [`induction_ok`](../../Fox/History/Cycle/Induction.lean). The proof object records cleanliness, a frame invariant, coverage of sources, local region conditions, driver availability, readiness and descent. A consumer can now write

```lean
have check := ok.drivers _ (known seen) e d
have cert := ok.ready g hg _ (inside k hk)
have h := ok.descent g hg ranked a ha inside
```

The checker still generates the same query lists. The transformation concerns how a successful check is used. It proves that the accepted evidence supplies these facts. It makes no claim that one can recover the original evidence from the facts. In particular, a frame invariant on reachable logs can be weaker than the universal preservation checks from which it follows.

This also explains where to stop removing list helpers. [`History.flat_ok`](../../Fox/History/Checks.lean) specializes `Extension.all_flatMap`, which is `List.forall_mem_flatMap`. The trial removes the outer layer. It keeps one rewrite that preserves the head `AllSatisfied` and applies it once to named groups such as bounds, silence and drivers. A single isolated lookup uses the library theorem directly. The evidence constructor now owns the concatenation order.

The pilot also shares the field projection and commit test with existing definitions. Moving the evaluation equation to the exact expression that history simplifies eliminates `History.field_evaluate`. One exchange proof needs to unfold `Extension.read`. The separate function equality in commitments still earns its place because a partially applied read function is passed on as a value.

**Failure worth retaining.** Removing the equality instance for `Journal.Book` in [Bound](../../Fox/Equivalence/Bound.lean) compiled locally. The library then failed in migration review and CLI journal comparison. Deriving it once on [`Book`](../../Fox/Extension/Journal.lean) and removing both remote instances fixed the build. The linter's duplicate instance and instance diamond both disappeared. Duplicate definitions fell from eight to six. The history, extension and reissue suites passed. Moving the instance also changes the public Lean terms used for saved records, so this needs a separate compatibility decision.

### Typed operators and literal rewrite rules

[`Core.Comparison.correct`](../../Fox/Decision/Denotation.lean) already proves the comparison law once for all six operators. With an arbitrary typed operator, the proof for a guard can use this theorem directly. Once `.lt` has been printed as `"<"`, the simplifier sees a string literal. It cannot infer an arbitrary operator by inverting `Comparison.symbol`.

In a goal headed by `Expr.Holds (.op "<" x y) ρ`, `exact Core.Comparison.correct .lt ρ x y` works. On the baseline `simp only [Core.Comparison.correct .lt]` makes no progress. Changing the symbol definition to an `abbrev` gives the simplifier enough transparency to match a **specified** operator. The caller still needs to reduce its denotation.

```lean
-- Before
simp only [interval, holdsLe, val] at ok
-- Trial, with Core.Comparison opened
simp only [interval, correct .le, denote, val] at ok
```

All six literal theorems can be removed this way. The edited lines in eight consumer files grow from 21 lines and 1,410 bytes to 28 lines and 1,840 bytes. One module has a local theorem named `correct` and needs qualification or a renamed import. The ordinary deadline certificate and numeric refunds flow both passed. The trial's other change, `export Fox.Check (bind_ok)`, removes the only repeated theorem type while keeping 32 explicit references across four modules working. A Lean export resolves names for source elaboration. It leaves no second kernel declaration.

A prior trial on this same baseline made `Expr.holds` decide `Expr.Holds` directly. Both the guard and `decideStep` were definitionally equal to the old versions. The final patch changed 17 files, adding and removing 45 lines. A library build initially passed while the generated refunds proof failed. The [numeric proof emitter](../../Fox/Flow/Numeric/Generate.lean) had to unfold the additional predicate. The revised proofs passed. This is a poor trade for deleting one use of `beq_iff_eq`.

### Which information should survive parsing?

[Expression elaboration](../../Fox/Decision/Language.lean) returns an expression and a nominal type name. [Handler binding](../../Fox/Decision/Compile.lean) reads expressions back into quantities, guards and templates. The core then compiles these into expressions for selection, queries, evaluation and rendering. Changing one printed operator has a large reach. The identifier index contains 235 uses of `Expr.op` across 42 modules and 334 of `Expr.val` across 54, including definitions and proofs. These counts indicate the reach of the representation. A change could affect a smaller set.

[ReaderStudy.lean](ReaderStudy.lean) proves three statements about the existing readers by functional induction and reuse of `Guard.correct`, `Check.bind_ok` and the list traversal equations.

| Successful read | Proven observation | Why that observation |
|---|---|---|
| `Term.read e = .ok t` | `t.compile = e` | All accepted term constructors preserve the original syntax, including the test carried by a conditional. |
| `Template.read r = .ok t` | `t.compile = r` | Field names, order and multiplicity survive. Membership alone would lose information. |
| `Guard.read e = .ok g` | `∀ ρ, e.Holds ρ ↔ g.denote ρ` | Unary negation discards its second operand. Recompiling supplies a canonical operand. |

The counterexamples clarify exactly what this buys.

* The raw expressions `not(true, false)` and `not(true, true)` read as the same negation. An exact tree comparison would reject the first round trip. The truth values agree for every assignment.
* A conditional with the number two as its test passes `Term.read`. The evaluator takes the false branch and the SMT printer emits `(ite 2 3 4)`. The source expression checker rejects the numeric condition and accepts the otherwise identical Boolean one. The term proof preserves a raw test without establishing its sort.
* A hand-built `Term.round` can carry divisor zero. The reader rejects that encoding. Success in the direction “read then compile” gives no converse for arbitrary constructed terms.

These are boundaries of internal functions. The examples establish neither a surface-language defect nor general correctness of parsing, type checking or SMT rendering. In particular `Plan.Verified` quantifies over successful [binding and compilation](../../Fox/ExtensionProof.lean). A proof about readers alone does not establish that the binding implements every surface-language rule.

### Typed comparisons in handler binding

In [the printing process](../../docs/examples/printing.fox), `matching job, left` requires both fields of the incoming event to equal the saved fields. The keyword fixes the operator. [The binder](../../Fox/Decision/Compile.lean) now builds `Core.Guard.compare .eq` directly for each pair of terms. For a nonempty list of *n* fields this skips building and then reading *n* raw equality nodes and *n − 1* raw conjunctions. The term reader still checks the operands. The effect on elapsed time was not measured.

Three details determine whether that change preserves a saved decision.

* The first comparison stands alone. Later comparisons extend the tree on the left. Adding a leading `true` or reassociating the conjunction changes the compiled guards.
* Every name must resolve on both sides with the same nominal type. Two integer types can have identical bounds and still mean different things.
* A later name or type error takes precedence over an earlier malformed term. The loop retains the guard result in `Check` and inspects it after checking the field names. Moving the bind inside the loop would report the wrong error.

[The matching suite](../../tests/ProofTests/Matching.lean) proves equality of the complete `Check Guard` result for every body node, environment and list of names. The proof reduces a single field with the equations of `Guard.read`, then uses `List.forIn_cons`, `bind_assoc` and `pure_bind` for the loop. It has no well-formedness premise. A three-field process checks the line numbers and which refusal wins when both `matching` and `require` fail.

In a separate Lean comparison I placed the prior handler and compiler bodies beside the revised ones. Rewriting the loop and applying associativity of bind proved equality of the handler functions. Rewriting the handler then proved equality of `compile` on all input trees. This comparison shares the other compiler definitions and assumes the same input tree. Only the smaller loop comparison stays in the test suite. For an independent artifact check, the previous printing certificate recovered the exact source, and regenerating both Lean files produced identical bytes.

**Verification after integration.** All 73 proof suites, 171 CLI cases and 28 runtime suites passed. The MCP suite used the offline cache outside the sandbox. The comparison with the preceding executable found no differences over 60 plans. Kernel replay, duplicate proof checks and both strict comparisons of the 18 CI modules passed.

A separate strict comparison of `Fox.Decision.Compile` flagged changes to the bodies of `Fox.claim` and `Fox.compile`. In both exported terms the only difference was a reference to the private `bindHandler.match_3` becoming `bindHandler.match_1`. The two matchers agree after accounting for the name and Lean's generated binder identifiers. All 82 previous public declarations kept their types. The strict check still reports these two changes.

**Ordinary expressions.** [ComparisonStudy.lean](ComparisonStudy.lean) checks the six operators on the flattened binary node for `x op y` produced by `Scalar.binary`. The two bindings have one common type name. Their expressions, the remaining environment and schema, source line and domain are arbitrary. A direct typed comparison with the ordered-key check gives exactly the result of `predicate` followed by `Guard.read`, including errors. This statement concerns that node shape. It does not cover every expression tree.

The study supplies `Cost` and `Count` as different types with the same range. Discarding the names makes the direct path accept equality. The source checker reports a type mismatch. Ordinary `when` and `require` expressions still need name resolution and type checking, and their operator arrives as text. Recognising a second grammar for this shortcut would duplicate the shared elaborator. The six literal rewrites also serve raw verification conditions built independently of handler binding.

The [next experiment](expression-elaboration.md) retained the checked predicate until construction of `Term.select`. Its diagnostic counterexample concerns hand-built environments. The operator change can be applied separately, preserving the original validation order.

## Other boundaries worth keeping separate

| Area | Finding and action |
|---|---|
| [Decision contracts](../../Fox/Decision/Soundness.lean) | Keep the distinction between unique enabled **occurrences** and equality of answers. Two enabled branches with equal outputs still conflict. `execution_sound` connects query satisfaction to the executable API. |
| [Certificates](../../Fox/Certificate/Generate.lean) | `AllSatisfied.nil` and `cons` have zero explicit library callers in the index. They construct emitted evidence. `AllSatisfied.append` also splits it into local, extension and history facts. Retain the names until the template and saved artifacts are addressed together. |
| [Wire calls](../../Fox/Portable/Attach.lean) | Remove a repeated bind theorem, preserve the successful intermediate values. The [CLI field proof](../../Fox/CLI/Decision/Fields.lean) adds a converse to `Check.traversed`. A successful traversal gives membership, while constructing a successful traversal from totality takes a separate argument. |
| [Clock zones](../../Fox/Flow/Zone/Product.lean) | Matrix satisfaction, product satisfaction and membership of a union carry different quantifiers. The simple list rules retain these predicates for later rewrites. Preserve [projection](../../Fox/Flow/Zone/Projection.lean) obligations about enabled batches and skipped participants. |
| [Equivalence](../../Fox/Equivalence/Guards.lean) | `cut` rewrites an integer bound using a successor or negated comparison. The proof depends on integer discreteness. Keep the arithmetic proof even if comparison dispatch becomes typed. |
| [Undo and timers](../../Fox/Certificate/Source.lean) | Two programs with the same six-field `Source.core` can differ on `canUndo`. The extra bit in `executionImage` is necessary. A journal clears annotations in `Journal.executable`. For that comparator alone a separate pilot proved that comparing the cores of the two executable programs and the journal specs gives exactly the existing Boolean result. |
| [Linked comparisons](../../Fox/Equivalence/Bound.lean) | The pinned compiler declined automatic `DecidableEq` and `LawfulBEq` derivation for the recursive `Node` containing `Array Node`. Whole linked models still compare programs containing nodes. [Timed erasure](../../Fox/Equivalence/Timed.lean) proves observable agreement, while [the CLI](../../Fox/CLI/Diff/Exact.lean) also branches on exact equality when choosing a comparison method. Preserve that distinction. |
| [Journal](../../Fox/Extension/Journal.lean) | Four of five dead-private warnings arise along the `@[csimp]` path from list distinctness to a hash-set scan. The fifth, `Duty.tag_evaluated`, appears in two explicit simplification lists. Check compiler use and simplification before deleting any of them. |
| [Host integration](../../integrations/vowfox_mcp.py) | The adapter calls the executable. Keep evidence conversion inside Lean. There is no reason to translate the proof vocabulary into each host language. |

The linter also reports one proof clone and three proof variants. Signed up and half-up rounding have different offsets. Contract fields and ordered work lists have different payloads. Clock and time checks distinguish strict from inclusive bounds. Journal and linked checkpoints carry different replay conditions. The common tactic sequences alone give no new mathematical abstraction. The 24 unused-public advisories likewise need a consumer check, especially in flow builders and command entry points.

### The eight equal definition pairs in the baseline

| Pair | Recommended owner or reason to defer |
|---|---|
| `History.commits`, `VC.commits` | The existing rule test in `VC`. Tested in the history trial. |
| `History.field`, `Extension.field` | Share the lookup and its default-zero equation. Tested in the history trial. |
| `Cycle.fired`, `History.dispatch` | One history-level translation from the timer assumption to the internal event. Test both a named event and expiry. |
| `Migration.Accelerate.path`, `Migration.Paths.path` | Expose the projection on `Paths.Node`. It intentionally drops the ages while retaining the ordered event names. |
| `Migration.relabel`, `RouteMap.retag` | Put the record tag update below both clients. Keep their distinct transport premises. |
| `Migration.tokens`, `Node.spelling` | Reuse the syntax projection after checking its import path and token order. |
| `Boolean.leaf`, `Scalar.token` | Both construct a childless syntax node. Prefer a node constructor below both elaborators if editing this area. |
| `CLI.Diff.Receipts.bare`, `Portable.Receipts.bare` | Both strip the first and last characters. Verify both inputs are already quoted before exposing a shared helper. |

## Compatibility of the independent trials

A kernel recheck and an interface comparison answer different questions. [CI](../../.github/workflows/proofs.yml) compares 18 selected modules. I also compared the definitions directly affected by each trial using the same strict axiom policy.

| Trial | 18-module comparison | Additional comparison |
|---|---|---|
| Row sharing | Pass | Prepared and RouteMap report 44 removed declarations, 11 type changes and 9 value changes, including generated structure declarations. |
| Progress evidence and shared equality | Five violations | The eleven edited modules report 26 violations. CI sees two removed book instance declarations, type and value changes for derived saved equality, and a type change for `Reissue.complete`. |
| Comparison symbols and bind export | Pass | Four defining modules report seven removed theorem declarations and two type changes. The latter differ only in generated binder names when inspected structurally. |

The failures are evidence of interface changes. None of the three patches should be treated as a drop-in update. A previous certificate can also fail [exact regeneration](../../Fox/Application/Original.lean) if a proof template changes, even when both versions compile. Preserve an old certificate and test recovery explicitly before changing emitted text.

The [follow-up](#typed-comparisons-in-handler-binding) adopts a typed path for field matching and records the limit on ordinary comparisons.

## Reproduction

Use the pinned compiler and the two tools in [the proof workflow](../../.github/workflows/proofs.yml). Build `09474f2` separately to obtain a reference executable. Run these checks in the updated checkout.

```text
lake build Fox vowfox tests cli-tests
lake env lean scientific-guide/uncertainty/ReaderStudy.lean
lake env lean -DwarningAsError=true scientific-guide/uncertainty/ComparisonStudy.lean
lake env .lake/build/bin/tests matching
lake env leanchecker Fox
lake env .lake/build/bin/tests
lake env .lake/build/bin/cli-tests
lake env python3 runtime/tests .lake/build/bin/vowfox
```

For behavioural comparison, pass the updated and baseline executable paths, in that order, to `python3 runtime/tests/compare.py`. For the recovery check, run `lake env .lake/build/bin/vowfox generate --out <empty-directory> docs/examples/countdown.fox` in each checkout. In the updated checkout run `lake env .lake/build/bin/vowfox extract --original --out <recovery-directory> <baseline-directory>/App_Support_Countdown.proof.lean`. Compare `Support.Countdown.fox` with the original input and compare the two pairs of generated Lean files.
