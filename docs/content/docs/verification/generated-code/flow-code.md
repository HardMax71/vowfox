---
title: Run linked processes from Lean
sidebar:
  label: Run a flow
  order: 3
---

The [dispatch flow](../../../../examples/dispatch/flow.fox) links a sale to a packing job. While the warehouse packs the first parcel, the next sale cannot take the bench. The host needs to track both orders together to enforce that limit.

## Generate a flow

```sh
./vowfox generate --out /tmp/dispatch examples/dispatch/flow.fox
./vowfox verify examples/dispatch/flow.fox /tmp/dispatch/App_Dispatch_Flow.proof.lean
./vowfox extract --against examples/dispatch/flow.fox /tmp/dispatch/App_Dispatch_Flow.lean
```

If you have an older application built with `fox_flow` or an array-based adapter, regenerate it from the original flow and participant files before extraction. Use `start` to initialise the indexed runtime and `state.population` to read the array.

## Dispatch a batch

Call `start n` with a population size declared in the file. The result is `some state` for a supported size. The application creates all $$n$$ cases even when the proof used two slots.

1. Call `state.availableAt i dt`. Case indices start at zero in the host, so Fox case 2 is index 1. The elapsed time $$dt$$ is in milliseconds. If a case already has overdue work, only its expiry at zero delay is available.
2. Pick an attempt and call `state.dispatch attempt`. The [runtime](../../../../../Fox/Flow/Runtime.lean) validates its index, saved fields, clocks and input.
3. On `.ok (some commit)`, keep `commit.state` and deliver `commit.work` in order. A refusal or an ordinary request blocked by capacity returns `.ok none`. Keep the old state in that case. An invalid attempt or a blocked expiry returns an error.

For a large price range, `availableAt` builds the entire list. If the caller already has an input, construct a `Fox.Flow.Host.Attempt` directly and call `state.dispatch`. Supply the case index, the case sampled by `Fox.Flow.Host.atDelay boundModel state.population[i]! dt` and the delivery. Keep the fields in declaration order and use the case’s key representatives. Dispatch checks the supplied tuple directly, including its bounds, key aliases and timer priority.

One batch changes one case. The runtime subtracts that case's previous resource use, adds its new use and checks whether it has another expiry pending. This avoids scanning all other cases. Keeping old versions of the array alive can still cause a copy on update. Lean proves that `Runtime.availableAt_eq` and `Runtime.dispatch_eq` preserve the [host's](../../../../../Fox/Flow/Host.lean) choices and results, including errors.

When updating an existing caller, read the array from `state.population`. The generated functions `available state i dt` and `dispatch state attempt` use the index. To work with an array directly, use `Fox.Flow.Host.availableAt boundModel population i dt` and `Fox.Flow.Host.dispatch boundModel population attempt`. These calls scan for overdue cases and [count resource holders](../../../../../Fox/Flow/Batch.lean) on demand.

A flow that [uses other flows](../../language/flows.md#can-a-flow-use-another-flow) generates one flow library with all their participants in it. The inner flows get no library of their own. You can still tell the parts by their names, such as `Text.Legal`.

Keep the participant certificates alongside the flow proof. Extraction prints the flow file and `--against` compares the participants and their imports as well.

## Recover capacities and links

A generated flow library constructs `boundModel` from [typed declarations](../../../../../Fox/Flow/Builder.lean). The [independent reader](../../../../../Fox/Application/FlowExtract.lean) reads participants, links, restrictions, inputs and `claims` from those declarations. The reader recovers the executable declarations directly. Comments preserve the optional version label, spacing, the author's comments and the exact participant and library files. The [driver](../../../../../Fox/Application/Flow.lean) regenerates the module to check the worker definitions and host adapter. The theorem `flow_roundtrip` covers both the reader and the driver.

For a second example, [Shared](../../../../examples/shared.fox) allows only one AI draft at a time across all tickets. Generate the library before trying the edit below.

```sh
./vowfox generate --out /tmp/shared examples/shared.fox
```

Copy `/tmp/shared/App_Shared_Flow.lean` to `/tmp/shared/Changed.lean`. In the copy, change `.capacity "Agent" 1` to `.capacity "Agent" 2`. Keep the retry rules beside the recovered flow so the checker can find both participants.

```sh
cp examples/retry.fox /tmp/shared/
./vowfox extract /tmp/shared/Changed.lean > /tmp/shared/shared.fox
./vowfox check /tmp/shared/shared.fox
```

The recovered file says `capacity Agent 2`. The checker now reports a failed assertion. A in case 1 starts a draft. B in case 2 starts another at the same time. Neither ticket has released the agent.

Run `./vowfox extract --against examples/shared.fox /tmp/shared/Changed.lean` to see the mismatch with the original flow. Use `verify` to check a saved proof against the intended source.

Standalone proof files still use `fox_flow` to reconstruct the model. An application proof instead checks the library's executable model against the original Fox files.
