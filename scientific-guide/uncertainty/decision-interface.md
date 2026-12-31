# Which policy answered the call?

A support ticket can be retried through 300,000 ms. One millisecond later the timer has already moved it to a human queue. At that instant two versions of the [same policy](../../docs/examples/deadline.fox) both refuse the retry with `Closed`. One cancels the draft and assigns the ticket to a person. The other only cancels it. A comparison of the last answers misses an abandoned ticket.

The [startup experiment](../../tests/CLITests/Binding.lean) removes that assignment from a valid plan. Ordinary startup accepts the edit. Startup with the original certificate refuses it before the first call. Replacing the plan after readiness leaves the running policy unchanged. This separates three questions.

1. Did the owner approve the rules? The host chooses and protects the approved evidence.
2. Is the worker using those exact rules? Check the source set and plan at startup.
3. Does the complete reply follow from those rules? Check that connection for every parsed request in Lean.

## Design choices

An existing service already knows which facts it has observed. The smallest useful integration is a function from those facts and the saved case to a complete reply. For an order service that might mean mapping an authenticated payment callback to a payment event. No amount of syntax comparison tells us whether an amount denotes euros or cents. Test this conversion at the service boundary. Leave the choice of branch, expiry order and requested work in the policy.

| Approach | What it establishes | What remains for this problem |
| --- | --- | --- |
| Extract a policy from handlers | Agreement on the particular constructs the extractor recognises | Map database reads, timer callbacks, annotations and service idioms in every language. Lost contract intent cannot be inferred. |
| Generate equivalent handlers | Each host can use its own types and deployment model | Establish that each backend preserves the same decisions, or validate each output. |
| Compare traces | A concrete disagreement is a useful counterexample | An unvisited state, clock interval or order of edits may still disagree. |
| Load one executable policy | The service calls the function related to the checked model | Pin the worker, map observations correctly, preserve saved state and honour all returned work. |

[OPA separates evaluation from policy management](https://www.openpolicyagent.org/docs/integration). Here that division lets a host check its chosen policy once and call it many times. [Cedar uses an executable Lean specification and differential testing against its production implementation](https://docs.cedarpolicy.com/other/security.html). Its [schema validation rules](https://docs.cedarpolicy.com/policies/validation.html) illustrate why the application still has to meet the declared input contract. We use a single Lean evaluator, a separate semantic relation for ordinary turns and tests across host boundaries. Writing a second evaluator just for each calling language would reintroduce the translation problem.

The maintained integration surface is [the executable protocol](../../runtime/protocol/). Host teams control their own process supervision, serialisation and resource limits. A caller can use ordinary startup with a protected plan or require proof replay before sending a request. A shared client library would add another release and compatibility surface while leaving each service responsible for the meaning of its inputs.

## What is checked

A reviewer can follow the path from the [certificate generator](../../Fox/Certificate/Generate.lean) or [flow generator](../../Fox/Flow/Evidence.lean) to [the common contract](../../Fox/Portable/DecisionProof.lean). Two statements go into each standalone certificate for an executable policy.

* `executablePolicy` witnesses that the recorded syntax actually prepares a conforming policy. A theorem conditional on successful preparation alone could hold for a broken loader that always failed. This witness uses an empty scope identifier. The universal statement covers the actual identifier used for saved data.
* `executableDecisions` covers every preparation from those trees. If the parsed snapshot has those trees and [`Pack.against`](../../Fox/CLI/Pack.lean) succeeds, the candidate bytes equal the canonical plan and the returned policy conforms. This includes the dependency order and final newline. The checker loads from the compared snapshot. It never needs a second read of the plan.

In a source certificate `parsed` denotes the recorded syntax. Replaying a proof checks its derivation. At startup [the CLI](../../Fox/CLI.lean) treats the submitted files as evidence, recovers the source set in isolation, reruns the strict checks, reconstructs the proofs and compares the artefacts. A submitted Lean command never becomes a startup hook. Only after success does the worker acknowledge `sourceCertified`. This sequence of file operations is implementation code, tested separately from the pure theorem.

| Policy | Consequence at the boundary of parsed JSON | Important qualification |
| --- | --- | --- |
| [Ordinary](../../Fox/Portable/OrdinaryProof.lean) | A successful reply is equivalent to decoding, a permitted source batch and rendering. At every elapsed time in an accepted interval the frame and ordered answers agree. The post-turn age either tracks elapsed time or resets. | An interval that straddles the deadline can be inconclusive. An error supplies no transition. The service supplies the time bounds. |
| [Journal](../../Fox/Portable/JournalProof.lean) | A successful reply witnesses a well-formed command, ledger submission and its rendered result. A refused edit preserves the ledger and identifiers. | Consistency follows from replay or a consistent prior checkpoint. |
| [Linked flow](../../Fox/Portable/LinkedProof.lean) | The checked model, including annotations, is the loaded model. A successful reply uses a checked population size, an admitted scheduling representative and a concrete batch with the supplied delay and event. A blocked batch preserves the population and requests no work. | Concrete reachability from replay or a genuine prior checkpoint is distinct from reachability in the representative search. Transferring an arbitrary temporal property between them needs a separate proof. |

For a journal or flow the result is an implication for successful calls, including business refusals. It does not classify every possible decoding error or prove that every request succeeds. The [shared delivery result](../../Fox/Portable/Attach.lean) checks the history extension or reload of the returned checkpoint. Preservation of an old checkpoint means equality of JSON values. Different serialisations of a value can have different bytes.

### How independent is the check?

The Lean kernel checks the resulting terms. A mistaken certificate generator must still produce a proof of the stated theorem. See [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) for the distinction between a checked term and trust in the definitions and environment. The two sides share codecs and parts of the model. In particular the journal result refers to `Journal.submit` and the linked result to `batch`. These results connect the worker to those definitions. They do not independently rederive the domain rules from a customer interview.

An assurance claim about the machine code would require a further argument. For comparison, [CompCert specifies preservation between particular source and target languages](https://compcert.org/man/manual001.html). This work makes no such claim for the Lean native compiler. Trust extends to the toolchain and its modules, the input parser, JSON codecs, filesystem, host integration and transport. The host can always bypass the worker or provide false observations.

## Trying to break the design

| Experiment | Observation or required response |
| --- | --- |
| Edit only whitespace in an approved plan | Startup comparison fails even though the JSON value is unchanged. |
| Append an executable command to a certificate | Reconstruction fails the file comparison. The test checks that the command created no file. |
| Replace one nested source or remove a participant proof | Verified startup with the old evidence fails. |
| Start a plain worker when the application requires proof replay | The plain greeting lacks `sourceCertified`. The host must refuse it. [Startup tests](../../tests/CLITests/Binding.lean) check the verified greeting. |
| Launch a worker from another checkout’s Lean environment | Proof startup requires the packaged modules or the Fox modules of the local Lake build. An unrelated search path fails before readiness. |
| Replace *both* policy and proof with another valid pair | The check can succeed. Protect the release identity separately. |
| Restore a well-shaped but invented checkpoint | Shape and scope cannot prove provenance. Retain the authoritative state or replay an authoritative log. |
| Change a policy with active cases | [Review the entire roster](../../docs/content/docs/verification/checks/commands.md#review-a-complete-live-population) and switch it as one unit. Starting a worker performs no migration. |
| Receive a timeout and a refused input together | Persist the full resulting case and ordered work. The host handles scheduling, delivery and retries. |

The [published transcripts](../../runtime/protocol/) give application teams the same observable contract across languages. [The executable tests](../../runtime/tests/lines.py) cover both sides of the deadline, an uncertain interval and a UTF-8 diagnostic. The [interface tests](../../runtime/tests/interface.py) compare advertised inputs with real decisions, including fixed offers and forbidden internal deliveries. An agent can use `describe` to discover these types and `decide` to simulate a turn. A proposed change to a contractual amount or deadline still needs an answer from its owner.

A service can adopt the interface gradually by replaying recorded observations and comparing complete replies before switching authority. Keep one authorising path for each live case. No generated handler, per-language rule annotations or Vowfox-owned database enter the design.
