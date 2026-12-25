**Choose the compact archive to try Vowfox on Linux x86-64.** All three downloads include Z3. You can run `check` and `replay` without installing Lean.

| Download | When to choose it |
| --- | --- |
| [Compact archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64.tar.gz) | Includes examples and the `lean-toolchain` file. Use a local Lean installation for `prove`, `verify` and `generate`. |
| [Compact executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64) | The same executable without the examples. Choose this if you already have a project. |
| [Full executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64-full) | Run every command offline without installing Lean. The bundled Lean compiler and libraries account for the larger download. |

### What changed

`vow verify` now checks saved evidence against your current Fox files without running Z3. **Regenerate v0.0.1 certificates** with `vow prove` or `vow generate` before verifying them.

`prove`, `generate` and `verify` now require complete coverage by default, including every participant in a flow. Use `--allow-partial` for a draft. Failed requirements still stop the run.

`vow replay` compares the order and contents of recorded requests. The [shipment cancellation example](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/replay/fulfillment.vow) shows how a refund can have the wrong amount even when the order reaches the expected state.

### Try the compact archive

After downloading the archive, use the [GitHub CLI](https://cli.github.com/) to verify it before extracting.

```sh
gh release verify-asset @TAG@ vow-linux-x86_64.tar.gz -R HardMax71/vowfox &&
tar xzf vow-linux-x86_64.tar.gz &&
cd vow-linux-x86_64 && ./vow check examples/limit.vow
```

For proofs and code generation with a compact build, install [Elan](https://lean-lang.org/install/) and the [matching Lean toolchain](https://github.com/HardMax71/vowfox/blob/@TAG@/lean-toolchain). From the extracted directory, run `elan toolchain install "$(cat lean-toolchain)"`.

For either executable, substitute its filename in the verification command, then run `chmod +x` on the file. See the [compiler guide](https://vowfox-site.fly.dev/docs/verification/) for details.
