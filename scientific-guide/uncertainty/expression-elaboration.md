# Which information must survive expression binding?

Keep the six source relations as data. Use Lean's decision procedures to evaluate them. Preserve the name of a quantity until the last substitution that can change its meaning. These choices solve different problems.

Consider a process with a saved count `n` and an incoming count `k`. An event above the saved count is refused. Otherwise the result is

```fox
(if k == n then round_down(n * 2 / 3) else n - k)
```

For `n = 7`, requests of 7, 1 and 8 give 4, 6 and a refusal respectively. [The regression test](../../tests/ProofTests/Operators.lean) asks the application compiler to certify this rule against separate contracts for equality, a smaller request and a larger one. A generated proof must relate the conditional to those three cases. Simply comparing two copies of the conditional would miss that obligation.

## Which part belongs to a library?

The parser needs to distinguish six questions, including `x < y` and `x <= y`. A three-way comparison supplies one of three answers. On equal inputs both questions see the same answer, yet only one accepts it. The operator must remain identifiable during substitution, symbolic comparison, solver printing and proof generation. A bare function also loses the structural equality and hashing used by expression tables.

| Candidate | Experiment | Decision |
|---|---|---|
| Lean [decidable propositions](https://lean-lang.org/doc/reference/latest/Type-Classes/Basic-Classes/) | Case analysis on the operator lets Lean infer every integer decision procedure. The evaluator branches on the same proposition as the semantics. | Used in [Language](../../Fox/Decision/Language.lean). |
| Lean [Ordering](https://lean-lang.org/doc/api/Init/Data/Ord/Basic.html) and [integer laws](https://lean-lang.org/doc/api/Init/Data/Int/Compare.html) | `NativeComparison.byOrder` proves that inspecting `compare a b` implements all six relations for arbitrary signed integers. | Useful when the ordering is already available. Here it costs an extra dispatch table. |
| [Lake.ComparatorOp](https://lean-lang.org/doc/api/Lake/Util/Version.html#Lake.ComparatorOp) | It has the right six names. Its version parser accepts `=`, `≤`, `≥`, `≠` and rejects `==`. Its evaluator works on versions. | We would still need the Vowfox codec, integer semantics and structural instances. |
| [Mathlib.Ineq](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Ineq.html) | Only equality, weak and strict inequality remain after normalisation. | Reversing operands or negating equality obscures the original relation before diagnostics and printing. |

Two small executables tested the Lake option under Lean 4.37.1 with the project's `-linitialize_minimal` link setting. Each printed the result of testing 3 and 4 for each input token. The standalone reader linked to 6,143,408 bytes. The Lake version linked to 19,869,592 bytes. Both built. These are sizes of the probes on this machine. A full application may share more code. The deciding issue is that Lake would replace only the declaration of six constructors.

## What changed in the compiler?

[Expression binding](../../Fox/Decision/Language.lean) resolves a source comparison with `Core.Comparison.read`. The table uses `Comparison.symbol` as its source of spellings. A closed `Operator` carries a comparison, a rounding mode, an arithmetic operation or a Boolean connective. The nominal checker still rejects ordered keys and comparisons of distinct quantity names. A hand-built syntax node with an unknown operator now fails before it could enter the evaluator.

```lean
| .op (.cmp c) x y => if c.denote (val env x) (val env y) then 1 else 0
```

Here `c.denote` selects an ordinary Lean proposition such as `a = b` or `a ≤ b`. The executable uses the existing integer instances. There is no second evaluator table for the six relations and no unknown-operator panic. The integer 1 still represents a true guard in the shared evaluator.

[Guard compilation and reading](../../Fox/Decision/Denotation.lean) carry the same tag both ways. A single simplification theorem, `Comparison.correct`, now matches the comparison directly. The six literal rewrites disappeared from [Normalize](../../Fox/Decision/Normalize.lean). [NativeComparison.agrees](NativeComparison.lean) checks a Boolean interpreter against the compiled guard for every guard and assignment. [ComparisonStudy](ComparisonStudy.lean) compares binding results on a flattened binary node, including errors.

Source trees still contain tokens. The syntax walkers that expand source constructs and reconstruct the original program still use them. The SMT and Lean printers spell the same relation differently, for example `distinct` and `≠`. No AST comparison needs to infer disequality from either spelling.

The scalar and Boolean expanders still operate on syntax. They obtain their relations from the same reader and render new comparison tokens with `Comparison.symbol`. The core binder and numeric flow search use `requiresOrder` to distinguish equality tests from order tests. [Guard equivalence](../../Fox/Equivalence/Guards.lean) matches the typed constructors directly. [Deadlines](../../Fox/Extension/Commitment.lean) use the same relation for the clock obligation and its diagnostic. The correctness proof still compares the obligation with an independently stated inequality. The [certificate source interpreter](../../Fox/Certificate/Source.lean) also keeps its own spelling rules.

## Why keep the original validation order?

Three builds used the same starting checkout, based on `09474f2` with the preceding representation and matching changes. Each was compared with the executable built before this experiment.

| Build | What flowed through the operator loop | What happened at a name lookup |
|---|---|---|
| Direct binding | Either a term with its nominal name or a guard | Read the supplied raw expression as a term or guard immediately. |
| Direct binding with typed operators | The same intermediate values, with closed operators in the compiled expression | Same early read. |
| Adopted version | An expression with closed operators plus the nominal name | Preserve the supplied expression until the consumer needs a term or guard. |

The first two builds made `bindHandler` consume a guard or template directly and let raw callers project a compiled expression. They retained a predicate up to construction of `Term.select`. The constructor still accepts an arbitrary `Expr`. Inputs to the binder also arrive via an existing `Env`, which can carry arbitrary expression and name pairs. The early read moved work to every lookup.

A diagnostic experiment used `x == y` at line 7. Both types have bounds 0 through 42. A hand-built environment labelled the expression `true` as `Cost` and labelled `y` as `Count`. The original checker reports `line 7: type mismatch Cost and Count`. The early reader stops at `expected a linear expression`, losing the line and both names. A malformed key in an ordered comparison similarly hides `ordered key`. Conversely, a numeric expression labelled `Bool` can pass the original conditional check on hand-built input. Early reading rejects that input. These cases distinguish internal APIs. The ordinary source checker rejects numeric tests.

All three versions gave the same diagnostics on eight invalid files. The mutations covered an ordered key, mixed nominal names, a numeric condition, a Boolean output, zero division, an unresolved name inside an already ill-typed conditional, `=` and `≤`. Both direct builds also reproduced the reference decisions. Their diagnostic change is a reason to require typed inputs before moving the reader.

## What can disappear during expansion?

Consider two states, `A(n: Count)` and `B(n: Cost)`, and give both types the bounds 0 through 4. In a handler shared by A and B, write `allow(state.n, event.k)`. Suppose `allow` takes two counts but checks only whether its second argument is positive.

The old scalar pass looked up the first variant. With A first it saw a count, then it expanded the call to a test of `event.k`. The later compiler had no reference to `state.n` left to check. A contract with `on any` could lose an argument in the same way when one source supplied a cost and another supplied a count. Both inputs compiled before this change. The [regression suite](../../tests/ProofTests/Nominal.lean) exercises both and reverses the order of the states.

[Shared scopes](../../Fox/Decision/Scope.lean) now resolve the available fields before expanding policy bodies. `Table.lookup_common` proves that lookup returns a value precisely when the collection of scopes is nonempty and every scope returns that value for the key. Each lookup uses the first match, so a later entry cannot hide a conflicting type. An unused field may differ between variants. Pattern alternatives may bind differently named fields to the same alias if their types agree.

The scalar pass applies this rule to shared handlers, invariants, contracts and covers. A wildcard event selector ranges over source messages. It excludes sinks and timer wakes. A wildcard state selector includes the empty fresh state. The route compiler applies the same lookup rule to the fields of the selected routes. The theorem concerns the rows passed to the lookup. Tests check how the compiler selects those rows.

## Substitution has two obligations

[The existing substitution theorem](../../Fox/Decision/Contracts.lean) establishes equality of integer evaluations under the appropriate assignment. It accepts arbitrary replacements. Replacing `n` by `true` in the running example produces

```smt2
(ite (= state_k true) (round_down (* true 2) 3) (- true state_k))
```

The evaluator can assign a number to that tree. Its Lean rendering compares an integer with `True`. In a query printed by [Fox.script](../../Fox/Check/Solver.lean), cvc5 1.1.2 rejected the equality between Int and Bool. Z3 5.5.0 answered `sat`. Both accepted the control using an integer variable. The example uses a deliberately malformed replacement. Solver acceptance alone cannot establish that the tree was well sorted.

[Nominal typing](../../Fox/Decision/Typing.lean) gives a judgement `Form` for the canonical resolved fragment. Its derivations are proofs. They add no per-expression fields to the runtime tree.

1. `Typed` checks the first visible binding of each name against its label. `Bool` denotes a test. Storage fields have already passed through Boolean lowering. For such a schema, `typed_scope` proves that reading `state.n` gives a variable `state_n` of the declared type, even if a name occurs twice.
2. [`expression_typed`](../../Fox/Decision/Elaboration.lean) proves that a successful call to `expression` returns a tree of the reported type. The schema must reserve `Bool` and the input environment must be typed. The proof follows the reader's recursion and its loop over operators, including the test and both branches of a conditional.
3. `Fields.bound_substitution` follows the projection into schema order. The first matching argument must be a data value compatible with its target field. A name outside the schema is unchanged.
4. `Form.subst` preserves the test sort or the same named data sort under simultaneous substitution. `Form.replaceFields` supplies the necessary replacements after a successful projection. In the [record test](../../tests/ProofTests/Nominal.lean), replacing `next_n` yields the caller's `next_m`, even though the same record gives `m` the new value 2.
5. [`Form.construct`](../../Fox/Decision/Elaboration.lean) combines these results for a successful call to `construct`. Given typed fixed values and caller bindings, it derives the type of every computed argument from `expression_typed` and every shorthand argument from lookup. Substituting the resulting fields into a well-typed consumer preserves its type.

`Form.readable` shows that reading a typed tree and recompiling it returns exactly that tree. For a successful call to `predicate`, apply it to the result of `predicate_typed`. The [study](ElaborationStudy.lean) pairs readability with the value theorem in `afterSubst`. It also covers typed replacement tables outside record construction in `Accepts.fits`.

A second example supplies the literal 7 labelled `Cost` for a `Count` field. The bare number can be typed as a new literal of either type. `Accepts` rejects the substitution before erasure. This is the information that cannot be reconstructed at the end of the pipeline.

The `billing` theorem evaluates the real binder on flattened scalar nodes with `decide +kernel`. It derives the result type from `typed_scope` and `expression_typed` before renaming the saved field. Its table has two entries for the same field. Reversing them puts a Boolean first and makes the replacement inadmissible.

### Where do the inputs come from?

The [compiler](../../Fox/Decision/Compile.lean) used to represent a route tag by a dummy `true` labelled with a state or event name. Such an environment cannot satisfy `Typed`. Direct Lean callers now pass `routeTags s e` as the last argument to `expression`, `predicate` or `construct` when they need `is`. A tag can decide `state is A` without making `@state` a value. Calls without tags default to an empty table. A malformed multiplication node with a non-numeral factor now returns a line-specific error.

[Storage.lean](../../Fox/Decision/Storage.lean) proves `schemas_storage` for the actual schema reader. A successful read reserves the core predicate name `Bool` and excludes unlowered predicates from fixed fields and from every state, input and output row. The proof maintains that invariant during each list traversal using [Lean’s loop rule](../../Fox/Decision/Traversal.lean).

[Environment.lean](../../Fox/Decision/Environment.lean) then proves `Storage.handlerEnv` for the function called by `bindHandler`. Given this schema property and a successful lookup of the current state, every successful call returns a typed local environment and a typed table of fixed fields. The context contains the declared state fields and the fields of the selected event. A missing event contributes an empty row, as it does for a timer. The proof tracks lookup after insertion. An alias changes the name used by a handler while its expression still points to the original qualified field. Fresh handlers take fixed values from the opening event. Later handlers carry them from the saved state. `Typed.common` interprets a shared environment in each contributing route and `Typed.next` extends the context with a stored next row.

The [two-step test](../../tests/ProofTests/Nominal.lean) opens a case with a fixed identifier and a count of two. It then receives a fee of three. Both fields are called `n` and both allow 0 through 4. The saved alias keeps type `Count` and the input alias keeps type `Cost`. Interchanging them must fail, as must shadowing the fixed identifier. The valid case preserves the identifier.

### Which handler produced the answer?

The same test now emits `Billing.Charge`. The author supplies the count before the fee, while the port declares the fee first. The resulting request has fee three and units two. A second check tries to use the fee for both fields. The compiler rejects the request even though both values would fit the numeric bounds.

[`Storage.handler`](../../Fox/Decision/Handler.lean) follows the binder from the two input rows to the decision tree. A matching clause compares two terms of the same type. Each written condition is a predicate. Every commit uses a declared state and declared sinks. For each template, `List.Forall₂` pairs executable terms with declared fields in order. The proof checks the name and nominal type of each pair. A membership test alone would allow an extra or reordered field.

[`Nominal.compiled`](../../Fox/Decision/Routes.lean) derives the state lookup that the environment proof assumes. Every route belongs to a declared state and either a declared event or a timer for that state. Adding contracts and default claims preserves these facts. Given successful snapshot compilation and a successful `decideStep`, `Nominal.selected` identifies a typed action whose evaluation yields that exact answer, including the ordered work.

These are statements about the resolved program. They do not establish numerical bounds, correct printing or the sort of ground expressions after [history compaction](../../Fox/History/Model.lean).

## Evidence and migration

The initial operator migration touched 37 production modules. Most edits replace an operator literal in a constructor or pattern. The runtime protocol and the `.fox` syntax are unchanged. The [Lean migration table](representation-audit.md#updating-lean-callers) gives examples for direct callers.

Certificates embed `repr` of the checked query. For the billing case, both application files were 2,830 bytes and identical. The proof grew from 58,769 to 70,843 bytes. In [printing](../../docs/examples/printing.fox), the embedded journal program also changed the application file. Its size grew from 17,252 to 19,841 bytes and the proof from 168,582 to 212,742 bytes. This is an intentional break in the representation of generated evidence. [Exact extraction](../../Fox/Application/Original.lean) rejects the old billing certificate. Regenerating from the approved source and extracting from the new certificate returned the original bytes.

[Rounding](../../Fox/Decision/Operator.lean) evaluates the rational quotient with Mathlib. The [certificate simplifier](../../Fox/Certificate/Simplify.lean) rewrites those operations to the integer expressions used by Z3 on positive divisors. This lets the generated proof check bounds using integer arithmetic. The [signed examples](../../tests/cases/rounding.fox) exercise all three choices below zero.

### Checks

The original [differential run](../../runtime/tests/compare.py) packed 60 plans. It exercised startup for 12 history or flow plans. For 48 ordinary plans it expanded 1,450 case steps into 5,681 accepted and 11,687 malformed or invalid requests. The reference and candidate agreed on every comparison. For invalid requests that comparison retains diagnostic codes and severity. The eight source diagnostics described above were checked byte for byte separately.

Kernel replay passed on the current modules. The strict comparison of the 18 modules selected by CI found no violations among 551 checked public declarations. These modules exclude the definition of `Expr`. Its constructor change is deliberately source incompatible. Both duplicate checks reported zero. The study proofs use only `propext`, `Quot.sound` and `Classical.choice`.

The follow-up on shared scopes and record construction passed 75 proof suites, 171 CLI cases and 28 runtime suites. The CLI count includes 25 MCP cases run separately with cached dependencies. All 15 Lean studies in this directory passed with warnings treated as errors. The two new modules also passed the linter's checks for similar definitions, instances and proofs.

For this follow-up the reference executable already had typed operators. Repeating the 60-plan comparison found zero differences. The billing application and proof matched that reference byte for byte, and exact extraction reproduced the input file. This comparison covers executable plans. The two previously accepted source programs above now fail before execution.

The reader proof and tag change were checked against the build with shared scopes. Both the original and the [reduced test corpus](../../tests/README.md#which-repetitions-are-intentional) agreed with that build on all 60 plans. The billing files again matched byte for byte and extraction recovered the source. Kernel replay passed. The linter found no duplicate definitions, similar definitions, duplicate instances, diamonds, proof clones or proof variants in `Scope`, `Typing` and `Elaboration`.

```text
lake build Fox vowfox tests cli-tests
lake env lean -DwarningAsError=true scientific-guide/uncertainty/NativeComparison.lean
lake env lean -DwarningAsError=true scientific-guide/uncertainty/ElaborationStudy.lean
lake env lean -DwarningAsError=true scientific-guide/uncertainty/ReaderStudy.lean
lake env lean -DwarningAsError=true scientific-guide/uncertainty/ComparisonStudy.lean
lake env .lake/build/bin/tests operators
lake env .lake/build/bin/tests nominal
lake env .lake/build/bin/tests example/fees
lake env leanchecker Fox
```

Use `python3 runtime/tests/compare.py .lake/build/bin/vowfox /path/to/previous/vowfox` for differential execution. Compare the files emitted by `generate` separately. Equivalent replies do not imply identical proof text.
