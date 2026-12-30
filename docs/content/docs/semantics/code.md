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

## What crosses the application boundary?

Two shops can make the same refund decision today even though only one promises to pay at most once. A handler alone cannot recover that promise. [Pack the approved files](../verification/checks/commands.md#run-a-checked-process), including contracts, imports and examples, and check the exact bundle against the source proof.

In the development build each standalone process or executable flow certificate includes [two results](../../../../Fox/Portable/DecisionProof.lean). `executablePolicy` constructs a policy from the checked syntax. `executableDecisions` covers every successfully prepared instance and relates [the exact bundle check](../../../../Fox/CLI/Pack.lean) to that syntax. For a flow the model includes the participant annotations and the checked population sizes.

For ordinary processes [a successful parsed call](../../../../Fox/Portable/OrdinaryProof.lean) is equivalent to decoding the input, taking a permitted source turn and rendering its result. Every elapsed time in an accepted interval yields the same frame and ordered answers, with a corresponding elapsed age. The [comparison with the reference call](../../../../Fox/Portable/Call.lean) includes validation failures. Both calls share the field codec. Equality alone cannot detect an error shared by both.

[Journals and linked flows](../../../../Fox/Portable/History.lean) replay committed inputs. A successful journal reconstruction preserves ledger consistency, and a refusal leaves the ledger unchanged. A reconstructed flow starts from the declared population. Each step needs an authorised scheduling representative and a successful concrete batch. The representative may have different key values or clock ages. These lemmas do not establish that every concrete history satisfies every assertion on an abstract graph.

The host must authenticate facts and supply the right history, edition and clock. The proof does not cover JSON parsing and printing, native compilation, transport, storage or delivery. Test the mapping from service data independently.
