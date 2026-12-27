---
title: Profile a proof
sidebar:
  order: 2
---

The [refund file](../../../../examples/refund.fox) checks who can approve a claim and how many payment requests it can produce. Proving those claims can take longer than running the checks. To find out why, time the compiler first, then inspect the Lean work for that claim. Run these commands from a [source checkout](../checks/index.md#build-from-source).

## Where does proof time go?

After `lake build`, compare `time lake exe vowfox check docs/examples/refund.fox` with `time lake exe vowfox prove --out /tmp/shop docs/examples/refund.fox`. To measure Lean alone, replay the saved certificate from the repository root.

```sh
lake env lean -s65536 --profile -j1 -DElab.async=false /tmp/shop/Shop_Returns.lean
lake env lean -s65536 -j1 -DElab.async=false -Dtrace.profiler=true \
  -Dtrace.profiler.output.pp=true -Dtrace.profiler.output=/tmp/shop/profile.json \
  /tmp/shop/Shop_Returns.lean
```

The source build of `vowfox` passes `-s65536` to Lean. This gives each worker a 64 MiB stack for large embedded syntax trees, including the [nine fulfillment orders](../checks/recorded-cases.md#replay-a-cancellation).

The first command reports time spent elaborating definitions, executing tactics and checking proofs. The second saves a trace for [Firefox Profiler](https://profiler.firefox.com/). It can contain source text and example data. Keep private traces local. One thread and sequential elaboration make it easier to attribute costs. Use ordinary `prove` runs for end-to-end comparisons.

## Find the expensive step

For a process, look for `sourceAccepted` and `checked` in the trace. The first checks the parse trees against the grammar and the bytes verified by `exactInput`. The second checks each state and event pair against the local rules and postconditions.

For a flow, profile the participant certificates and the file ending in `-Flow.lean` separately. In a graph proof, `graphChecked` verifies the successors and `flowChecked` checks the temporal assertions. In a clock zone proof, look for `controlsChecked`, `batchesChecked` and `zonesChecked`. A slow proof of any of these claims can dominate a run even when Z3 answers quickly.
