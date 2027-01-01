# Vowfox JSON Lines protocol v1

The application starts `vowfox run PLAN.turn` once. It supplies the saved facts and one observation per line. The executable holds the policy in memory, evaluates each request independently and returns the complete decision. Your application chooses its process management, storage, timer service and delivery mechanism.

## Check a conversation

From the unpacked standard or proofs distribution, use a fresh working file and run

```sh
set -eu
work=$(mktemp -d)
./vowfox pack examples/deadline.fox > "$work/plan.turn"
./vowfox describe "$work/plan.turn"
./vowfox run "$work/plan.turn" < protocol/deadline.requests.jsonl > "$work/replies.jsonl"
diff -u protocol/deadline.replies.jsonl "$work/replies.jsonl"
```

An empty diff means the executable reproduced the transcript. In a source checkout, use `.lake/build/bin/vowfox`, `docs/examples/` and `runtime/protocol/` respectively. Each pair uses the same relative path as its source under `examples/`. Feed the requests unchanged to your own integration and compare the parsed replies in order. Preserve JSON types, exact numbers and array order. Object member order and spacing are immaterial.

| Inputs | Expected output | Distinguishing case |
| --- | --- | --- |
| [Deadline](deadline.requests.jsonl) | [4 replies](deadline.replies.jsonl) | At 300001 ms a refusal carries two earlier requests. The last row uses an age interval. |
| [Printing](printing.requests.jsonl) | [4 replies](printing.replies.jsonl) | A duplicate count preserves the corrected balance. |
| [Dispatch](dispatch/flow.requests.jsonl) | [2 replies](dispatch/flow.replies.jsonl) | Another case holds the only bench. The blocked purchase emits no work. |
| [Review](review/release.requests.jsonl) | [2 replies](review/release.replies.jsonl) | One signature changes two linked participants. |
| [Paired checkout](advanced/paired-checkout.requests.jsonl) | [4 replies](advanced/paired-checkout.replies.jsonl) | Two deadlines coincide. The second wake must precede the next external input. |

## Startup

Choose the approved executable, plan and evidence independently of request data. The plan includes all source text. Protect it accordingly.

| Command | First line on successful startup |
| --- | --- |
| `vowfox run PLAN.turn` | No greeting. The first line answers the first request. |
| `vowfox run --ready PLAN.turn` | `{"ready":true}` |
| `vowfox run --ready --proof CERTIFICATE.lean PLAN.turn` | `{"ready":true,"sourceCertified":true}` |

Ordinary mode loads a previously checked and protected plan. The `-worker` download contains just the executable and licence notices. Supply the approved plan separately. Packing and checking source use additional tools. Proof mode checks the exact plan bytes including the final newline and reconstructs and checks the certificates with Lean before serving. Use the proofs distribution, the indicated Lean version and all participant certificates. A standalone worker cannot borrow proof modules from another checkout through `LEAN_PATH`. In a source build run under `lake env` with that build’s own Fox modules first. `--proof` also works without `--ready`. The proof check uses saved evidence. Neither mode invokes a solver per request.

With `--ready`, require the expected greeting before sending any observations. A failed check ends the process. Never silently retry with weaker settings. The greeting describes the startup check. The host chooses which valid policy to trust. Replacing a file does not change a running worker.

## Framing and errors

* Write one UTF-8 JSON object per line to stdin. Terminate it with LF, flush, and read through LF on stdout. Escape newlines within strings. Use unique object keys. Keep diagnostics on stderr separate. There is no request identifier for multiplexing. Serialise access to each stream.
* Each request gets one reply, in order. Successful domain replies have `decision` equal to `commit`, `reject` or `blocked`. Inspect the complete reply before saving state or delivering any work.
* An invalid line or inconclusive observation gives `{"error":"…"}`. It supplies no replacement state or work. Diagnostic text can change. The worker continues with the next line. For example, an age interval from 300000 to 300001 in the deadline retry crosses the expiry boundary.
* Close stdin to signal EOF. Normal exit is 0, or 1 if any line produced an error. A domain refusal or blocked batch alone does not set exit 1. Startup failure exits 2 before any greeting. Unexpected EOF, truncated replies and process failures require recovery by the host. Do not infer a business decision from a broken connection.
* Bound resource use in the host. The worker never writes a case, schedules a timer, retries a delivery or performs a requested external effect.

## Request and reply shapes

Use `vowfox describe PLAN.turn` to inspect the prepared policy or `vowfox describe --proof CERTIFICATE.lean PLAN.turn` to repeat verification for inspection. `vowfox describe --source FILE.fox` checks the source directly. The inventory identifies public ports, states, outgoing requests, field domains and timing constraints. An event declaration alone cannot determine today's outcome.

An event without data can be a string. For a payload use `{"port":"Desk.Request","fields":{"amount":5000}}`. Keep integers exact and pass fixed-scale decimals as strings such as `"42.00"`. Use labels for choices. Keys contain ASCII letters, digits and `_@.-`. Use only declared fields.

| `protocol` | Supply on each line | Save and handle |
| --- | --- | --- |
| `ordinary` | `state`, `fields`, `stack` and `event`. Begin at `fresh`. Empty fields and stack can be omitted. For timed states supply `ageMs` or inclusive `ageRangeMs` with `min` and `max`. | The returned frame, age and wake information. `answers` lists the ordered transitions. `decision` describes the last answer. Use the top-level `requests` once, including work from any earlier expiry. |
| `journal` | Prior data, `id`, `revision` and `event`. Give each new command a unique ID and the expected revision. | The returned history or checkpoint, revision, credits and work. A refusal preserves the journal. |
| `flow` | Joint prior data, checked `cases`, one-based `case`, elapsed `afterMs` and a qualified `event`. Follow the declared offers. The evaluator handles internal links. | Save the whole population's history or checkpoint, work and `pendingWake`. `records` describes the selected case. A blocked batch leaves the population unchanged. |

For a journal or flow, begin with `"history":[]`. Return the committed history intact on each call. To switch to a checkpoint, add `scope` with `edition` and either `caseId` or `populationId` as nonblank strings. Supply the returned `checkpoint` unchanged with the same scope on subsequent calls. Supply exactly one of `history` and `checkpoint`. Protect ownership, freshness and provenance outside Vowfox.

For an ordinary case, the host supplies elapsed age and schedules `wake` from `wakeInMs` or handles the returned range. For a linked case, measure `afterMs` from its last commit, including time across blocked attempts. Deliver a pending wake at zero delay before other work. Keep the roster and its order fixed. Changing editions requires a separate whole-roster migration.

## Versions

`describe` reports `wireFormat: "vowfox.jsonl/1"` for this conversation and `format: "vowfox.interface/1"` for the inventory itself. The saved plan has its own `vowfox.turn/4` format. None of these identifies the business edition. Check the version on the same executable you deploy. Treat an absent or unfamiliar wire version as unknown.

Within v1, readers should tolerate additional optional response members. Changes to required fields, framing, decision meanings or ordering require another wire version. Pin the approved policy separately because changing the business rules can change a decision without changing the protocol.
