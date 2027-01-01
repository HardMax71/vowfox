---
title: Compiler guide
sidebar:
  label: Install or build
  order: 1
---

Use the local compiler to check private rules. The installation command checks two small files. [Refund limit](../../../../examples/limit.fox) sends a $50 claim for review. [AI handoff](../../../../examples/handoff.fox) assigns a ticket to a person if the agent is unsure or stays silent for five minutes.

<span id="what-the-compiler-checks"></span>
<span id="why-a-passing-check-can-have-warnings"></span>

If you already have `vowfox`, [check a refund claim](commands.md), [read a diagnostic](results.md), [see why a check can pass with warnings](results.md#what-does-partial-coverage-mean) or [compare a rule with recorded orders](replay.md).

## Install Vowfox

The [v0.5.0 release](https://github.com/HardMax71/vowfox/releases/tag/v0.5.0) includes standard and proofs archives, plus a worker archive for services that already have an approved plan.

| Archive | What it runs |
| --- | --- |
| `vowfox-linux-x86_64.tar.gz` | `check`, `replay`, `diff`, `decide`, `migrate`, `cases`, `pack` and [`run`](commands.md#run-a-checked-process), with nothing else to install |
| `vowfox-linux-x86_64-proofs.tar.gz` | The same, and `prove`, `verify`, `recertify` and `generate` after you install Lean |
| `vowfox-linux-x86_64-worker.tar.gz` | Development build with just the executable and licence notices. Use `describe PLAN.turn` and `run PLAN.turn` on a plan prepared separately. |

On Linux ARM64 or Apple silicon, replace `linux-x86_64` with `linux-arm64` or `macos-arm64`. Keep the extracted directory together when checking policy sources. It includes Z3, examples and the top-level `./vowfox` executable. For ordinary decisions, an approved plan and the executable suffice.

Use a recent [GitHub CLI](https://cli.github.com/) to download a specific version. [Verify the release and the archive](https://cli.github.com/manual/gh_release_verify-asset) before extracting anything.

```sh
set -e
repo=HardMax71/vowfox
tag=v0.5.0
file=vowfox-linux-x86_64.tar.gz
gh release download "$tag" -R "$repo" -p "$file"
gh release verify "$tag" -R "$repo"
gh release verify-asset "$tag" "$file" -R "$repo"
tar xzf "$file"
cd "${file%.tar.gz}"
./vowfox --version
./vowfox check examples/limit.fox examples/handoff.fox
```

For `prove`, `verify`, `generate`, `pack --proof`, `extract --original`, `run --proof` and `describe --proof`, set `file` to the archive with `-proofs` in its name. Install [Elan](https://lean-lang.org/install/) and run `elan toolchain install "$(cat lean-toolchain)"` from the extracted directory. `./vowfox` selects that toolchain, and proofs then run offline.

The included Z3 needs macOS 13.3 or a Linux with libstdc++ and glibc 2.27, or glibc 2.38 on ARM64 (Ubuntu 24.04 or Debian 13). On an older system, delete `runtime/bin/z3` and put your own [Z3](https://github.com/Z3Prover/z3/releases) on your PATH.

### Verify where a download came from

[GitHub locks the tag and assets](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases) when the release is published. A separate [build attestation](https://docs.github.com/en/actions/how-tos/secure-your-work/use-artifact-attestations/use-artifact-attestations) identifies the workflow and source commit that produced the file. To check both against the tag, run these commands from the download directory.

```sh
sha=$(gh api "repos/$repo/commits/$tag" --jq .sha) &&
gh attestation verify "$file" -R "$repo" --deny-self-hosted-runners \
  --signer-workflow "$repo/.github/workflows/ci.yml" \
  --source-ref refs/heads/main --source-digest "$sha"
```

The [build workflow](https://github.com/HardMax71/vowfox/blob/main/.github/workflows/ci.yml) publishes a release when the version in `lakefile.toml` differs from the latest one. The compiler and documentation checks must pass on that `main` commit first, and only the publishing job can write releases. The older `v0.0.1-alpha` predates these checks.

### Upgrade from an older version

Since v0.1.0 the command is called `vowfox` instead of `vow`, and rules live in `.fox` files instead of `.vow`. The language is the same, so renaming your files is enough. Rename all of them: when you check a folder, `vowfox` reads only the `.fox` files and skips the others without a message.

Since v0.2.0 `round_down`, `round_up` and `round_half_up` are [reserved for rounding](../../language/values.md#can-a-rule-work-out-a-3-fee). If one of your fields has such a name, rename it.

Version 0.3.1 replaced standalone Python, Scala and Rust targets and the separate Rust interpreter with [a shared call](commands.md#run-a-checked-process). The old `vowfox.turn/2` bundles include the full source text. The format number identifies the reader a bundle needs. Keep your business edition, proof family, dependencies and verifier together.

The development build after v0.5.0 requires `vowfox.turn/4`. [Rounding below zero](../../language/values.md) changed. Workers reject earlier plans before signalling readiness, even for policies without division. Review negative intermediate values, recheck and prove the approved sources, then [pack and compare](commands.md#run-a-checked-process). Editing the format string by hand would skip that review.

In v0.5.0, applications integrate through [JSON Lines](commands.md#run-a-checked-process). If you used the v0.4.0 native library, start `vowfox run --ready PLAN.turn` instead and exchange the same request and reply objects over standard streams. Try the paired transcripts under `protocol/` in the archive. Keep the proof distribution and Lean for `--proof` startup.

Keep the [original verifier](https://github.com/HardMax71/vowfox/releases) for historical artefacts. Generated Lean proofs can embed the compiler's expression constructors. When upgrading from string operators to typed operators, recover any missing source with the old verifier first. Regenerate the application and its proof together from the approved `.fox` source. The operator change requires no edits to that source.

To bring compatible older source evidence forward, use `recertify` in a new directory. If inputs or proof obligations changed, use `prove` and review the new result.

If you use the MCP server, point your client at `vowfox_mcp.py` and rename `VOW_BIN` to `VOWFOX_BIN`.

## Use a coding agent

The standard and proofs archives include a [Vowfox skill](https://github.com/HardMax71/vowfox/tree/main/skills/vowfox) in `.agents/skills/vowfox`. Copy that directory into your project's `.agents/skills/` if your agent reads skills there. Give it the path to `vowfox`, the policy to preserve and a few independently approved cases. Ask it to run [exact replay](replay.md#require-complete-observations) and show any policy changes before editing the expectations.

Agents with shell access can use [JSON output](results.md#read-json-output) directly. For a local MCP client, use [uv](https://docs.astral.sh/uv/) to run the bundled [stdio server](https://github.com/HardMax71/vowfox/blob/main/integrations/vowfox_mcp.py). Use absolute paths in your client's configuration. A typical entry looks like this.

```json
{
  "mcpServers": {
    "vowfox": {
      "command": "uv",
      "args": ["run", "--script", "/opt/vowfox/integrations/vowfox_mcp.py"],
      "env": {"VOWFOX_BIN": "/opt/vowfox/vowfox"}
    }
  }
}
```

The first run downloads the Python dependencies. The tools accept source text by filename. For example, call `check` with `entry` set to `limit.fox` and `files` mapping that name to the file contents. Include sibling dependencies. Each call runs in a fresh temporary directory with a 90-second limit. `check` defaults to strict coverage, `prove` discards its temporary certificate, `diff` takes separate before and after file sets, `decide` returns proposed work and `replay` requires exact observations. Pass the original JSON Lines text as `log` to preserve decimal places. Keep customer data out of prompts and use redacted cases.

For a development build after v0.5.0 use `replay_history(files, entry, history)` for [overlapping calls](replay.md#can-overlapping-calls-explain-these-replies). Pass the original history JSON text. A matching schedule can coexist with a contrary one. Only the recorded facts are checked.

In v0.5.0 call `describe(files, entry)` first to find the public events, field constraints and outgoing requests. Call `decide` on the same sources to see which branch applies. Only ordinary processes support `explain`. An MCP simulation does not establish which policy a service loaded.

Vowfox v0.4.0 also exposes [`ask`](commands.md#choose-the-next-question). Pass `candidates` as a list of file maps with the same `entry` name, and `panel` as a list of request objects wrapped in `{"request": ...}`. Set `auto` to discover questions without a panel. A request can carry an `observed` raw reply or `confirmed` facts with provenance. The [`review_migration`](commands.md#review-a-complete-live-population) tool takes `before`, `after`, `entry` and the complete `snapshot` object. For an [approved quantity change](commands.md#check-a-promised-change), pass the Fox source text in `entitlements`. Omit the argument for exact agreement. The tool never writes to the host. Paths in the result start at `candidate1/`. Use the server and binary from the same checkout.

Set `explain` to `true` on [`decide`](commands.md#find-the-rule-behind-each-answer) for source locations. On [replay](replay.md#which-branches-did-the-log-exercise), set `coverage` to `true` to find untested branches and [blocked flow attempts](replay.md#which-attempts-used-the-bench). To save a [reproducible failure](replay.md#reproduce-a-disagreement), run the CLI locally.

## Build from source

Install [Lean with Elan](https://lean-lang.org/install/) and [Z3](https://github.com/Z3Prover/z3/releases). Put the `z3` executable on your PATH. From the repository root, run the following commands. Elan reads the [pinned Lean version](https://github.com/HardMax71/vowfox/blob/main/lean-toolchain). The first command downloads the prebuilt Mathlib modules for rational rounding. You can omit it to build the dependencies locally.

```sh
lake exe cache get Mathlib.Data.Rat.Floor
lake build
lake exe vowfox check --out /tmp/refund docs/examples/refund.fox
```

Open `/tmp/refund/Shop_Returns.review.md` to see each decision alongside its requests and the contract that applies. In a copy of the refund process, change `amount < limit` to `amount <= limit` and run the check again.

Z3 looks for inputs that exercise or break a rule. To get a proof that Lean can check independently, use `prove`. The second command rechecks the saved proof against your current files without running Z3.

```sh
lake exe vowfox prove --out /tmp/refund docs/examples/refund.fox
lake exe vowfox verify docs/examples/refund.fox /tmp/refund/Shop_Returns.lean
```

`lake test` checks the examples, reproduces rule mistakes and asks Lean to reject altered proofs. It also checks replay and delivery retries with in-memory inputs.
