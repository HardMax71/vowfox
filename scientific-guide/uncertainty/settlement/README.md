# Two internally consistent answers to a late confirmation

An order has already been paid elsewhere. Another provider reports settlement. The [approved policy](approved.fox) requests a charge investigation followed by a notification. An edit [removes both requests](removed.fox) and changes the expected answer too. Each file passes its own strict checks.

Try these commands from a development checkout. The third command exits 1 and identifies `ConflictingConfirmation`. The last command shows the changed work.

```sh
v=.lake/build/bin/vowfox
d=scientific-guide/uncertainty/settlement
"$v" check --strict "$d/approved.fox"
"$v" check --strict "$d/removed.fox"
"$v" check --against "$d/approved.fox" "$d/removed.fox"
"$v" diff --exact "$d/approved.fox" "$d/removed.fox"
```

## Keep the approval independent

A release job should obtain the approved file and its imports from a protected revision. Give the author or coding agent a separate copy to edit. The job must control its own executable, arguments and baseline. Checking a candidate against itself is uninformative.

The comparison requires complete coverage on both sides. It ignores layout, comments and changes to the decision body that preserve protected information. It keeps declared types, imported selections, helper policies, examples, progress claims, nested flow assertions, route identity, explicitness, undo, deadlines and ordered contracts. Changes to declaration order or equivalent restatements can require review. When a business owner changes the policy, review the new obligation and its consequences before replacing the baseline.

[The Lean theorem](../../../Fox/Decision/Baseline.lean) transfers the approved process obligations to each successful typed decision given a correct candidate and a successful projection comparison. The normal command uses the checker and solver. It issues no proof certificate and makes no claim that both implementations give identical answers where the contract leaves a choice. Use `diff --exact` for execution agreement and `migrate --review` for open cases.

## Which message is a duplicate?

The approved rule can issue the same work again on another settlement. If the owner wants one alert per payment attempt, the [per-intent example](per-intent.fox) remembers that a notification was requested. The caller must supply the correct payment identity and carry forward the returned state. Two deliveries of one confirmation and confirmations of two distinct payments require different observations. Vowfox cannot infer the distinction from a missing identifier or guarantee that a payment provider sent money only once.
