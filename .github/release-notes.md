**Choose the compact archive to try Vowfox on Linux x86-64.** All three x86-64 downloads include Z3. You can run `check` and `replay` without installing Lean.

| Download | When to choose it |
| --- | --- |
| [Compact archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64.tar.gz) | Includes examples and the `lean-toolchain` file. Use a local Lean installation for `prove`, `verify` and `generate`. |
| [Compact executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64) | The same executable without the examples. Choose this if you already have a project. |
| [Full executable](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-x86_64-full) | Run every command offline without installing Lean. The bundled Lean compiler and libraries account for the larger download. |
| [Linux ARM64 archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-linux-arm64.tar.gz) | Native compiler, examples and Fox modules. Install Z3 on your PATH and Lean for proofs. |
| [Apple silicon archive](https://github.com/HardMax71/vowfox/releases/download/@TAG@/vow-macos-arm64.tar.gz) | Native macOS compiler, examples and Fox modules. Install Z3 and Elan with `brew install z3 elan-init`. |

### What changed

[Two carts](https://github.com/HardMax71/vowfox/blob/@TAG@/examples/advanced/paired-checkout.vow) can each hold any of 99,999 prices. Vowfox now checks them together in 61 configurations. Lean verifies the payment rules and timer order, including simultaneous expiries. The [compiler guide](https://github.com/HardMax71/vowfox/blob/@TAG@/docs/verification/limits.md#what-if-a-price-has-99999-possible-values) explains when this reduction applies.

Use `vow decide --explain` to find the rule and contracts behind each answer. Add `--batch` to try independent requests from a JSON Lines file. When a search stops at a limit, `vow check --json` reports which budget ran out.

Use `vow replay --coverage` to see which branches a log exercised for each participant. Save a smaller failing case with [`--repro DIR`](https://github.com/HardMax71/vowfox/blob/@TAG@/docs/verification/replay.md#reproduce-a-disagreement). Review the files before sharing them. Even with `--redact`, the bundle keeps amounts, times and model text.

Each archive includes a [Vowfox skill](https://github.com/HardMax71/vowfox/tree/@TAG@/skills/vowfox) and an optional [local MCP server](https://github.com/HardMax71/vowfox/blob/@TAG@/integrations/vow_mcp.py).

### Try the compact archive

After downloading the archive, use the [GitHub CLI](https://cli.github.com/) to verify it before extracting.

```sh
gh release verify-asset @TAG@ vow-linux-x86_64.tar.gz -R HardMax71/vowfox &&
tar xzf vow-linux-x86_64.tar.gz &&
cd vow-linux-x86_64 &&
./vow check --strict examples/advanced/paired-checkout.vow &&
./vow replay --coverage --exact examples/dispatch/flow.vow \
  examples/replay/dispatch.json examples/replay/dispatch.jsonl
```

For proofs and code generation with a compact or ARM64 build, install [Elan](https://lean-lang.org/install/) and the [matching Lean toolchain](https://github.com/HardMax71/vowfox/blob/@TAG@/lean-toolchain). From the extracted directory, run `elan toolchain install "$(cat lean-toolchain)"`.

For either executable, substitute its filename in the verification command, then run `chmod +x` on the file. See the [compiler guide](https://vowfox-site.fly.dev/docs/verification/) for details.
