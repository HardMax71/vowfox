---
title: From Fox rules to executable code
sidebar:
  label: Compare code and rules
  order: 9
---

An inspector passes a $50 return. The [refund rules](../../../examples/refund.fox) require review at exactly $50 when that is the limit. Could the generated service instead ask for payment? Recovering the rule and checking the answer address two different parts of that question.

## What Lean checks

`check` evaluates the assignments [Z3](../../../../Fox/Check/Solver.lean) returns and relies on Z3 to exclude counterexamples. With `prove`, Lean reconstructs the obligations from the embedded source and checks the evidence for each one. The [certificate guide](../verification/lean/certificates.md#what-does-lean-prove) lists the theorems to inspect.

## Recover the original decision rules

For a supported process $$p$$, the [code generator](../verification/generated-code/generate.md#generate-and-recover-a-decision) produces a Lean decision function. The [reader](../../../../Fox/Application/Extract.lean) recovers the canonical rules and declarations. Layout and local binding names can change.

$$
\operatorname{extract}(\operatorname{generate}(p)) = \operatorname{normalize}(p)
$$

The [roundtrip theorem](../../../../Fox/Application.lean) proves this equality for every successful process generation. Both recovery and normalization must succeed.

## Compare the executable answer

To establish what the code does, Lean compares the emitted function with the source decision on every typed record $$s$$ and event $$e$$.

$$
\operatorname{runCase}(s,e) = \operatorname{some}(\operatorname{decide}_p(s,e))
$$

The generated theorem `runEncoded` compares the executable constructors with the records used for verification. Write $$C$$ for the corresponding encoding of a state, event or answer.

$$
\begin{gathered}
\operatorname{decideStep}(p,C(s),C(e))=\operatorname{ok}(a) \iff \\
\exists d.\ \operatorname{runCase}(s,e)=\operatorname{some}(d)\land C(d)=a
\end{gathered}
$$

The answers must agree down to the refusal reason or the saved fields and ordered requests. For timed processes Lean also checks the results of a whole turn. The host still has to authenticate messages and store the decision with its requests. Delivery remains the host's responsibility.

[Run the generated refund library](../verification/generated-code/generate.md) with claims one cent apart.

## What a frozen file can tell you

Two shops can run identical refund code. One shop promises at most one payment per case and the other makes no such claim. The executable branch alone cannot tell you which promise was checked. The generated file therefore carries the normalized process, contracts, assumptions and examples in a readable comment block.

The [native reader](../../../../Fox/Codegen/Recover.lean) retrieves that description without running the module. The [driver](../../../../Fox/Codegen.lean) checks that the saved description is canonical and regenerates the core with its types and rules. A changed guard, an extra request or even an added import fails the comparison. An internally consistent replacement could describe a different process. Compare with the approved source using `extract --against` or check the exact inputs with `verify`.

Fox checks that each admitted input enables exactly one rule. The [decision theorem](../../../../Fox/Codegen/Model.lean) uses that premise to prove that taking the first matching branch produces the same answer. The [roundtrip theorem](../../../../Fox/Codegen.lean) covers recovery of the saved normalized model. A printer bug could still turn `<` into `<=` consistently. The [test generator](../../../../Fox/Codegen/Scenarios.lean) uses the interpreter to calculate expected results before printing any native code. Run the [generated tests](../verification/generated-code/generate.md#what-the-tests-cover) with your compiler. The [comparison tests](https://github.com/HardMax71/vowfox/blob/main/tests/codegen/Render.lean) check all three languages against the interpreter used by `vowfox decide`. A proof of each language's executable semantics remains open.

### Why keep the core separate?

[Go](https://pkg.go.dev/cmd/go#hdr-Generate_Go_files_by_processing_source) separates generation from builds. [EF Core](https://learn.microsoft.com/en-us/ef/core/managing-schemas/scaffolding/) recommends keeping custom code outside files that scaffolding replaces. [OpenAPI Generator](https://openapi-generator.tech/docs/customization/#ignore-file-format) supports per-file exclusions. For a decision and its proof, a skipped file could leave two versions mixed together. Vowfox compares the whole requested set before writing any file.

[Protobuf descriptors](https://protobuf.dev/reference/java/api-docs/com/google/protobuf/Descriptors.FileDescriptor.html) preserve schema information that code alone can lose. Fox also needs the obligations that motivated the code. [Buf](https://buf.build/docs/breaking/rules/) distinguishes generated API compatibility from wire compatibility. A Fox change needs a separate behavioral review too. Moving the refund threshold by one cent leaves every constructor intact.

Stable output matters when reviewers read generated diffs. An [ogen ordering bug](https://github.com/ogen-go/ogen/issues/1655) caused repeated changes on identical inputs. Fox emits declarations and handlers in deterministic order and leaves timestamps and local paths out of native files. A new solver version can choose a different valid sample for a branch. Verification reuses the saved witnesses.

### Why our own printers?

Tools that compile Lean to other languages exist. [Lungo](https://github.com/machinefabric/lungo-rs) and [leanfran](https://github.com/conao3/lean-leanfran) accept any Lean program, so their output is shaped for a compiler. Lungo's Python calls a compiled library, and leanfran's needs its own runtime package. [Dafny](https://github.com/dafny-lang/dafny) and [Temper](https://github.com/temperlang/temper) compile their own languages, so we'd still need a printer from Fox to one of those. None of the four writes Scala.

A Fox process is much smaller than a Lean program. It has states, events, guards, requests and timers, and one small [printer](../../../../Fox/Codegen.lean) per language covers that. In return, a reviewer can read the refund rule in the generated file. Python and Scala run on their standard library and Rust adds only [num-bigint](https://docs.rs/num-bigint).

The core also carries its Fox text. Our [reader](../../../../Fox/Codegen/Recover.lean) uses it to recover the rules and to notice hand edits. A general compiler knows nothing about that text.

The price is that we maintain the printers, and no proof covers the code they print. So CI builds the examples in all three languages and [compares their answers](https://github.com/HardMax71/vowfox/blob/main/tests/codegen/Render.lean) with the Lean interpreter.

### Could we recover the rules without the saved text?

For an independent audit, parse the small subset that Vowfox emits. [Python's AST](https://docs.python.org/3/library/ast.html), [Rust's syn](https://docs.rs/syn/latest/syn/fn.parse_file.html) and [Scalameta](https://scalameta.org/docs/trees/guide.html) can read the syntax of each language. A reader would have to reconstruct field types, gate order, every branch, timer and request from executable definitions. It would also have to reject unknown calls and changes to the store or dispatch code. For example, changing the inspection guard to `<=` should recover a different rule even if the embedded text still says `<`.

The Lean reader already follows this approach. Native extraction currently reports a mismatch instead. Keep the approved Fox file as the place to edit a policy. If the original is lost, [restore the exact input files](../verification/generated-code/generate.md#recover-and-upgrade) before making a change. Replaying a few events can demonstrate a disagreement, but it cannot recover rules on paths the events never exercise.
