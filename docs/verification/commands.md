# Check a process and save the proof

In the [refund process](../../examples/refund.vow), the shop requests payment for small claims after inspection. At the approval limit or above, a manager has to decide first. Start with the unmodified file. Then try letting the shop pay at the limit and [read the difference](results.md#when-a-rule-breaks-a-contract).

## Run a check

Run these commands from the [release directory](../verification.md#install-vowfox). In a [source checkout](../verification.md#build-from-source), use `lake exe vow` in place of `./vow` so Lean can find the Fox modules. The commands that call Z3 or Lean directly use the source checkout and its development tools.

```sh
./vow --version
./vow parse examples/refund.vow
./vow check --out /tmp/shop examples/refund.vow
./vow prove --out /tmp/shop examples/refund.vow
```

| Command | What a successful run tells you |
| --- | --- |
| `parse` | The file follows the grammar. You can parse a library or a proposed language feature. |
| `check` | The declarations, rules, contracts and supplied examples passed their checks. Vowfox also explored the required histories or flow. |
| `prove` | Lean checked a certificate for the supplied files and the obligations derived from them. |
| `verify` | Lean rechecked the saved evidence against the current files, including dependencies and companion libraries. This command runs without Z3. |
| `replay` | The mapped outcomes and any recorded request lists agree on every included case. Check the warnings for missing data. |
| `migrate` | Two checked processes differ only by the specified state renames. |
| `generate` | Vowfox recovered the rules from the generated library and Lean checked the library's decisions. |
| `extract` | The library fits the supported format. Add `--against` to compare it with a particular source. |

## Choose what to save

Give `check` and `prove` one or more process or flow files. Keep each file's dependencies in the same directory. With `--out`, the compiler keeps a review, the queries for Z3 and, for `prove`, the Lean certificate. Without it, the proof is checked in a temporary directory.

Add `--verbose` to `check` or `prove` to see the solver counts and how many event sequences the compiler explored. For flows, it lists the external inputs and the number of reachable configurations or [clock zone control states](shared.md#how-do-several-timers-interact). When the compiler can check a large population with a few cases, it also shows [which slots represent which cases](shared.md#what-if-many-cases-share-an-agent).

```sh
./vow check --verbose examples/refund.vow
```

The compiler writes results to standard output and errors to standard error. Redirected errors use plain text. Set `NO_COLOR=1` to turn off highlighting in the terminal.

## Recheck a certificate

For the refund example, open `/tmp/shop/Shop_Returns.review.md`. To repeat either part of the check, run the following commands.

```sh
z3 /tmp/shop/Shop_Returns.smt2
lake env lean /tmp/shop/Shop_Returns.lean
```

The first command asks Z3 the individual questions again. A satisfying assignment is good news when a rule needs an example and bad news when the question asks whether a contract can fail. The second command rechecks the proof against the source saved in the certificate. To compare that snapshot with the files on disk, run the following command.

```sh
./vow verify examples/refund.vow /tmp/shop/Shop_Returns.lean
```

`verify` reads [saved answers](../../Fox/Certificate/Replay.lean) from the first line of each process certificate. It rebuilds the questions from the current Fox files, checks each witness against its question and asks Lean to prove each exclusion. For a flow, keep the participant certificates beside the flow proof. Vowfox reconstructs the flow and rechecks the assertions too.

Vowfox runs Lean only on files it writes in a temporary directory. It compares all the saved Lean files with those files byte for byte. Editing a comment, an import, a participant or a generated library can invalidate a proof. Use the same toolchain for both runs. Certificates from v0.0.1 lack the saved answers. Run `prove` or `generate` again to replace them.

When you use `--out`, Vowfox tracks the files it published for that input in a hidden `.vow-*` index. A new check or proof clears the previous report and evidence for the same path before reading the input. A failed generation clears its earlier application pair. Use separate directories for independent runs that share module names. Keep the index with the files.

[See what Lean checks](certificates.md) or [check whether a support ticket can stay open forever](progress.md).
