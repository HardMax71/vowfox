# One call from Python, Rust and Scala

Each example opens one local worker, sends one UTF-8 JSON object per line and returns the complete reply. Keep the handle open across calls. The service supplies the case and elapsed time on every call. The same worker can handle unrelated cases in sequence.

| Caller | Startup with a source proof | Per event |
| --- | --- | --- |
| [Python](client.py) | `with policy(library, executable, bundle, proof) as decide:` | `reply = decide(request)` |
| [Rust](client.rs) | `let mut policy = Vowfox::open_verified(exe, bundle, proof)?` | `let reply = policy.decide(&request)?` |
| [Scala 3](Client.scala) | `withPolicy(executable, bundle, Some(proof)) { decide => … }` | `val reply = decide(request)` |

Provide trusted absolute paths. Python uses the shared library, Rust uses the [runtime crate](../) and Scala uses standard streams. The request and reply are strings. Parse them with your application's JSON library and preserve exact integer and decimal values.

## Run all three

From a built source checkout with Lean, Z3, Python 3.11+, Rust, JDK 17+ and Scala CLI installed, run

```sh
lake env python3 runtime/clients/check.py
```

Run `lake build vowfox` first on a new checkout. Add `--offline` to the Python command to use cached Rust and Scala dependencies. The [test](check.py) builds the native library and clients in temporary storage. It checks [the deadline policy](../../docs/examples/deadline.fox) once with each startup mode and compares every reply byte for byte with the worker. Proof startup must also refuse a bundle with a single extra space.

| Supplied case | Expected reply |
| --- | --- |
| New ticket | Waiting for attempt one, with 300001 ms to expiry |
| Retry at 300000 ms | Cancel attempt one and draft attempt two. One millisecond remains. |
| Retry with elapsed time anywhere from 300000 to 300001 ms | Inconclusive clock reading. No replacement or work. |
| Retry at 300001 ms | Expiry queues the ticket. The retry is refused. Retain the queued state and both requests in order, `AI.Cancel` then `People.Assign`. |
| Unknown event `é` | The UTF-8 diagnostic retains the name. |

## Startup and failure

All three examples accept `EXECUTABLE BUNDLE [PROOF]` as arguments. Python also takes the native library path before `EXECUTABLE`. Omitting `PROOF` uses the existing pre-approved bundle workflow. Providing it requires a Lean-equipped worker and checks the exact bundle before accepting input. In a source checkout use `lake env` to expose the proof modules. Never fall back to ordinary startup on a verification failure.

After startup a row with `error` is a protocol result. Resolve the cause before continuing that case. An exception or a broken connection ends the session. A business refusal can carry earlier work, as the last row illustrates. See the [runtime guide](../README.md) for journal checkpoints, linked populations and clock ownership.
