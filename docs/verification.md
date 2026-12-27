---
title: Compiler guide
---

Use the local compiler to check private rules. The installation command checks two small files. [Refund limit](../examples/limit.vow) sends a $50 claim for review. [AI handoff](../examples/handoff.vow) assigns a ticket to a person if the agent is unsure or stays silent for five minutes.

<span id="what-the-compiler-checks"></span>
<span id="why-a-passing-check-can-have-warnings"></span>

If you already have `vow`, [check a refund claim](verification/commands.md), [read a diagnostic](verification/results.md), [see why a check can pass with warnings](verification/results.md#what-does-partial-coverage-mean) or [compare a rule with recorded orders](verification/replay.md).

## Install Vowfox

The [Linux x86-64 release](https://github.com/HardMax71/vowfox/releases/latest) has two builds. The compact archive includes the examples, the Fox modules and Z3. It downloads about 67 MiB and unpacks about 220 MiB on first use. Checking a process or replaying a log needs no separate Lean installation.

On Linux ARM64 or Apple silicon, set `file` below to `vow-linux-arm64.tar.gz` or `vow-macos-arm64.tar.gz`. Install Z3 on your PATH. On macOS, Homebrew provides [Z3](https://formulae.brew.sh/formula/z3) and [Elan](https://formulae.brew.sh/formula/elan-init) with `brew install z3 elan-init`. Keep the extracted directory together and run its top-level `./vow`.

Use a recent [GitHub CLI](https://cli.github.com/) to download a specific version. [Verify the release and the archive](https://cli.github.com/manual/gh_release_verify-asset) before extracting anything.

```sh
set -e
repo=HardMax71/vowfox
tag=v0.0.6
file=vow-linux-x86_64.tar.gz
gh release download "$tag" -R "$repo" -p "$file"
gh release verify "$tag" -R "$repo"
gh release verify-asset "$tag" "$file" -R "$repo"
tar xzf "$file"
cd "${file%.tar.gz}"
./vow --version
./vow check examples/limit.vow examples/handoff.vow
```

For `prove`, `verify` and `generate`, install [Elan](https://lean-lang.org/install/) and run `elan toolchain install "$(cat lean-toolchain)"` from the extracted directory. The compact executable selects that toolchain.

For offline proofs, download `vow-linux-x86_64-full` from the same release. Verify that file with `gh release verify-asset` before running `chmod +x vow-linux-x86_64-full`. Use `./vow-linux-x86_64-full` wherever the guide says `./vow`. This executable includes Lean and unpacks about 2.2 GB on first use. Both builds reuse files in your local data directory.

### Verify where a download came from

[GitHub locks the tag and assets](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases) when the release is published. A separate [build attestation](https://docs.github.com/en/actions/how-tos/secure-your-work/use-artifact-attestations/use-artifact-attestations) identifies the workflow and source commit that produced the file. To check both against the tag, run these commands from the download directory.

```sh
sha=$(gh api "repos/$repo/commits/$tag" --jq .sha) &&
gh attestation verify "$file" -R "$repo" --deny-self-hosted-runners \
  --signer-workflow "$repo/.github/workflows/ci.yml" \
  --source-ref refs/heads/main --source-digest "$sha"
```

For releases after `v0.0.6`, use `--signer-workflow "$repo/.github/workflows/release.yml"`. GitHub records the [reusable workflow](https://github.com/HardMax71/vowfox/blob/main/.github/workflows/release.yml) that signs the files.

The [build workflow](https://github.com/HardMax71/vowfox/blob/main/.github/workflows/ci.yml) compares the version in `lakefile.toml` with the latest release. When a new version is pending, the current `main` commit must pass both the compiler and documentation checks. Only the publishing job can write releases. It compares all ten uploaded files with the build digests and verifies the signed release before marking it latest. When the [download instructions](https://github.com/HardMax71/vowfox/blob/main/release/notes.md) change without a version bump, the job updates only the description of the matching latest release. The older `v0.0.1-alpha` predates these checks.

In v0.0.6, you can [trace a decision to its rule](verification/commands.md#find-the-rule-behind-each-answer), [save a failing replay](verification/replay.md#reproduce-a-disagreement) and [check two carts with independent prices](verification/flows.md#what-changes-with-two-carts). If you have certificates from an earlier version, use the matching compiler to verify them or run `prove` or `generate` again with the new compiler.

## Use a coding agent

Each archive includes a [Vowfox skill](https://github.com/HardMax71/vowfox/tree/main/skills/vowfox) in `.agents/skills/vowfox`. Copy that directory into your project's `.agents/skills/` if your agent reads skills there. Give it the path to `vow`, the policy to preserve and a few independently approved cases. Ask it to run [exact replay](verification/replay.md#require-complete-observations) and show any policy changes before editing the expectations.

Agents with shell access can use [JSON output](verification/results.md#read-json-output) directly. For a local MCP client, use [uv](https://docs.astral.sh/uv/) to run the bundled [stdio server](https://github.com/HardMax71/vowfox/blob/main/integrations/vow_mcp.py). Use absolute paths in your client's configuration. A typical entry looks like this.

```json
{
  "mcpServers": {
    "vowfox": {
      "command": "uv",
      "args": ["run", "--script", "/opt/vowfox/integrations/vow_mcp.py"],
      "env": {"VOW_BIN": "/opt/vowfox/vow"}
    }
  }
}
```

The first run downloads the Python dependencies. The five tools accept source text by filename. For example, call `check` with `entry` set to `limit.vow` and `files` mapping that name to the file contents. Include sibling dependencies. Each call runs in a fresh temporary directory with a 90-second limit. `check` defaults to strict coverage, `prove` discards its temporary certificate, `diff` takes separate before and after file sets, `decide` returns proposed work and `replay` requires exact observations. Pass the original JSON Lines text as `log` to preserve decimal places. Keep customer data out of prompts and use redacted cases.

Set `explain` to `true` on [`decide`](verification/commands.md#find-the-rule-behind-each-answer) for source locations. On [replay](verification/replay.md#which-branches-did-the-log-exercise), set `coverage` to `true` to find untested branches and [blocked flow attempts](verification/replay.md#which-attempts-used-the-bench). To save a [reproducible failure](verification/replay.md#reproduce-a-disagreement), run the CLI locally.

## Build from source

Install [Lean with Elan](https://lean-lang.org/install/) and [Z3](https://github.com/Z3Prover/z3/releases). Put the `z3` executable on your PATH. From the repository root, run the following commands. Elan reads the [pinned Lean version](https://github.com/HardMax71/vowfox/blob/main/lean-toolchain).

```sh
lake build
lake exe vow check --out /tmp/refund examples/refund.vow
```

Open `/tmp/refund/Shop_Returns.review.md` to see each decision alongside its requests and the contract that applies. In a copy of the refund process, change `amount < limit` to `amount <= limit` and run the check again.

Z3 looks for inputs that exercise or break a rule. To get a proof that Lean can check independently, use `prove`. The second command rechecks the saved proof against your current files without running Z3.

```sh
lake exe vow prove --out /tmp/refund examples/refund.vow
lake exe vow verify examples/refund.vow /tmp/refund/Shop_Returns.lean
```

`lake test` checks the examples, reproduces rule mistakes and asks Lean to reject altered proofs. It also checks replay and delivery retries with in-memory inputs.
