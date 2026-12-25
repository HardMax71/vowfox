**Choose the compact archive to try Vowfox on Linux x86-64.** All three downloads include Z3. You can run `check` and `replay` without installing Lean.

| Download | When to choose it |
| --- | --- |
| [Compact archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64.tar.gz) | Includes examples and the `lean-toolchain` file. Use a local Lean installation for `prove`, `verify` and `generate`. |
| [Compact executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64) | The same executable without the examples. Choose this if you already have a project. |
| [Full executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64-full) | Run every command offline without installing Lean. The bundled Lean compiler and libraries account for the larger download. |

### What changed

Vowfox can now prove that numbered retries use distinct keys and stay within the request limit. In the [shipment cancellation example](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/replay/fulfillment.vow), raising the limit to eight attempts used to exhaust the search. With the rules and contracts extended to 64 attempts, `check --strict` now passes. Very long retries can still exhaust the separate search for a path to the final refusal.

A shop can refuse a bank receipt for the wrong amount and accept the corrected receipt under the same event name. Set `"expect":"recorded"` in the [event map](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/replay/fulfillment.json) and supply an `outcome` for each event. The [eight sample orders](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/replay/fulfillment.jsonl) cover late replies, duplicate deliveries and handoff to a person.

If you have saved proofs for processes with retries or flows that use them, run `vow prove` or `vow generate` again. The new checks can change the evidence that `vow verify` expects.

### Try the compact archive

After downloading the archive, use the [GitHub CLI](https://cli.github.com/) to verify it before extracting.

```sh
gh release verify-asset @TAG@ vow-linux-x86_64.tar.gz -R HardMax71/vowfox &&
tar xzf vow-linux-x86_64.tar.gz &&
cd vow-linux-x86_64 &&
./vow replay --strict examples/replay/fulfillment.vow \
  examples/replay/fulfillment.json examples/replay/fulfillment.jsonl
```

For proofs and code generation with a compact build, install [Elan](https://lean-lang.org/install/) and the [matching Lean toolchain](https://github.com/HardMax71/vowfox/blob/@TAG@/lean-toolchain). From the extracted directory, run `elan toolchain install "$(cat lean-toolchain)"`.

For either executable, substitute its filename in the verification command, then run `chmod +x` on the file. See the [compiler guide](https://vowfox-site.fly.dev/docs/verification/) for details.
