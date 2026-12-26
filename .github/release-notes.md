**Choose the compact archive to try Vowfox on Linux x86-64.** All three downloads include Z3. You can run `check` and `replay` without installing Lean.

| Download | When to choose it |
| --- | --- |
| [Compact archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64.tar.gz) | Includes examples and the `lean-toolchain` file. Use a local Lean installation for `prove`, `verify` and `generate`. |
| [Compact executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64) | The same executable without the examples. Choose this if you already have a project. |
| [Full executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64-full) | Run every command offline without installing Lean. The bundled Lean compiler and libraries account for the larger download. |

### What changed

The [checkout flow](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/advanced/checkout.vow) accepts 99,999 prices. Vowfox now checks them in five configurations. Lean verifies that the same decisions hold across each price range, including whether the payment matches the amount on hold. At 30 minutes a matching payment starts shipping. One millisecond later the shop releases the stock and sends the payment to review.

The [numeric search](https://github.com/HardMax71/vowfox/blob/@TAG@/docs/verification/limits.md#what-if-a-price-has-99999-possible-values) handles one participant and one case after reduction, with at most one key and one bounded number per event or state. Linked flows and arithmetic updates still use explicit search.

`vow replay` now checks [undo and journal corrections](https://github.com/HardMax71/vowfox/blob/@TAG@/docs/verification/replay.md#replay-an-undo). It distinguishes a retried delivery from a new submission with a reused command ID. Use `--out` to save matching cases as Fox examples or histories that Lean can check.

### Try the compact archive

After downloading the archive, use the [GitHub CLI](https://cli.github.com/) to verify it before extracting.

```sh
gh release verify-asset @TAG@ vow-linux-x86_64.tar.gz -R HardMax71/vowfox &&
tar xzf vow-linux-x86_64.tar.gz &&
cd vow-linux-x86_64 &&
./vow check --strict --verbose examples/advanced/checkout.vow &&
./vow replay --strict examples/printing.vow \
  examples/replay/printing.json examples/replay/printing.jsonl
```

For proofs and code generation with a compact build, install [Elan](https://lean-lang.org/install/) and the [matching Lean toolchain](https://github.com/HardMax71/vowfox/blob/@TAG@/lean-toolchain). From the extracted directory, run `elan toolchain install "$(cat lean-toolchain)"`.

For either executable, substitute its filename in the verification command, then run `chmod +x` on the file. See the [compiler guide](https://vowfox-site.fly.dev/docs/verification/) for details.
