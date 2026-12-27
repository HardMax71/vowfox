---
title: From Fox rules to executable code
---

An inspector passes a $50 return. The [refund rules](../../examples/refund.vow) require review at exactly $50 when that is the limit. Could the generated service instead ask for payment? Recovering the rule and checking the answer address two different parts of that question.

## What Lean checks

`check` evaluates the assignments [Z3](../../Fox/Check/Solver.lean) returns and relies on Z3 to exclude counterexamples. With `prove`, Lean reconstructs the obligations from the embedded source and checks the evidence for each one. The [certificate guide](../verification/certificates.md#what-does-lean-prove) lists the theorems to inspect.

## Recover the original decision rules

For a supported process $$p$$, the [code generator](../verification/generate.md#generate-and-recover-a-decision) produces a Lean decision function. The [reader](../../Fox/Application/Extract.lean) recovers the canonical rules and declarations. Layout and local binding names can change.

$$
\operatorname{extract}(\operatorname{generate}(p)) = \operatorname{normalize}(p)
$$

The [roundtrip theorem](../../Fox/Application.lean) proves this equality for every successful process generation. Both recovery and normalization must succeed.

## Compare the executable answer

To establish what the code does, Lean compares the emitted function with the source decision on every typed record $$s$$ and event $$e$$.

$$
\operatorname{runCase}(s,e) = \operatorname{some}(\operatorname{decide}_p(s,e))
$$

The generated theorem `runEncoded` compares the executable constructors with the records used for verification. Write $$C$$ for the corresponding encoding of a state, event or answer.

$$
\operatorname{decideStep}(p,C(s),C(e))=\operatorname{ok}(a)
\iff \exists d.\ \operatorname{runCase}(s,e)=\operatorname{some}(d)\land C(d)=a
$$

The answers must agree down to the refusal reason or the saved fields and ordered requests. For timed processes Lean also checks the results of a whole turn. The host still has to authenticate messages and store the decision with its requests. Delivery remains the host's responsibility.

[Run the generated refund library](../verification/generate.md) with claims one cent apart.
