---
title: Run a generated decision
sidebar:
  label: Generate and recover rules
  order: 1
---

The shop sets a $50 review limit. An inspector passes a $49.99 claim and a $50 claim. Your application needs to request payment for the first and wait for a manager on the second. Generate a library from the [refund rules](../../../../examples/refund.fox) to try both calls. You can also [call a frozen core from Python, Scala or Rust](#freeze-a-python-scala-or-rust-core). If the application already has this code, [test it against the rules](../checks/cases.md) instead.

## Generate and recover a decision

The compiler generates a Lean library and a companion proof. Keep imported libraries next to the process. Recovery expands the selected declarations under their local names. The recovered file uses integer minor units, zero-based choice labels, inlined policies and expanded collection fields. Comments retain the original scale, label order and policy definitions. Use `--against` to check those declarations against the original source.

```sh
./vowfox generate --out /tmp/shop examples/refund.fox
./vowfox verify examples/refund.fox /tmp/shop/App_Shop_Returns.proof.lean
./vowfox extract --against examples/refund.fox /tmp/shop/App_Shop_Returns.lean > /tmp/Recovered.fox
./vowfox check /tmp/Recovered.fox
```

Keep `App_Shop_Returns.lean` and `App_Shop_Returns.proof.lean` together. The proof includes the emitted definitions and compares the adjacent file with the saved text on replay. To try the decision, append the following examples to a separate copy of the library.

## Call the refund decision

```lean
open App_Shop_Returns
example : runCase (.S_Pending 4999 5000) .E_Inspector_Passed =
    some (.commit .S_Requested [.W_Refunds_Pay 4999]) := by rfl
example : runCase (.S_Pending 5000 5000) .E_Inspector_Passed =
    some (.commit (.S_Review 5000) []) := by rfl
example : runCase .S_fresh (.E_Desk_Open 0 5000) = none := by rfl
```

`runCase` returns `none` for a field outside its range. A valid input returns either a refusal with its reason or a commitment with the saved record and ordered requests. Constructor arguments follow declaration order, with fixed fields first. The host must preserve the identity of keys and supply each field in the correct position.

## Handle a late answer

The support desk waits five minutes for an AI draft. A reply one millisecond late arrives after the ticket belongs to a person.

```sh
./vowfox generate --out /tmp/support examples/support.fox
```

For a timed process, generate [Support](../../../../examples/support.fox) and call `runTimed state ageMs input`. Supply elapsed milliseconds since stage entry. Use `none` for a wake and `some event` for an external message. The host can schedule the first overdue millisecond using `delayMs`.

```lean
open App_Support_Triage
example : runTimed (.S_WaitingForAI 1) 300000 none = some [] := by rfl
example : runTimed (.S_WaitingForAI 1) 300001 (some (.E_Agent_Confident 2)) =
    some [.commit (.S_WaitingForHuman 1) [.W_ReviewQueue_Assign 1],
          .reject "OutOfOrder"] := by rfl
```

Persist the ordered results together. A late refusal leaves the earlier escalation in effect. Keep the entry time on a same-stage update. A new stage starts at the time of the turn. An invalid input or an injected expiry returns `none`.

## Compare recovered rules

For a single process, the [reader](../../../../../Fox/Application/Extract.lean) imports only Lean's standard library. It reads constructors, range tests, matching, guards, answers and work from the executable code. Comments retain declarations such as contracts and examples. Extraction never executes the input file. The [driver](../../../../../Fox/Application.lean) checks that the result regenerates the same library. Arbitrary edits and reformatting can invalidate the target format.

Try changing the payment comparison in a copy of the library. `extract` prints the changed rule. With `--against`, it reports the difference. Comparison ignores comments, layout, redundant parentheses and local binding names. It expands shared handlers and names arguments in field order. It retains expression structure, clause order, refusal reasons and every request, including duplicates. The [roundtrip theorem](../../../../../Fox/Application.lean) establishes successful independent recovery of the normalized process whenever generation succeeds. A contract describes intent and can change without altering a handler. Use `--against` to detect such changes, or `verify` for the exact snapshot.

[Compare the source and executable answers](../../semantics/code.md), [connect a service](service.md) or [generate a flow](flow-code.md).

## Freeze a Python, Scala or Rust core

The returns team owns the refund policy. Your service owns the database, payment client and scheduler. Keep those adapters outside the generated directory. A normal application build compiles the reviewed files without calling Vowfox. Run generation explicitly when the policy changes.

Run the commands from the [release directory](../checks/index.md#install-vowfox). Choose `python`, `scala`, `rust` or `all`. The default target is `lean`.

```sh
./vowfox generate --target all --out target/returns examples/refund.fox
./vowfox verify examples/refund.fox target/returns/App_Shop_Returns.py
```

Types, rules and tests go into separate files. Your code imports the core, and the core exports the types.

| File | What it holds |
| --- | --- |
| `App_Shop_Returns` | The core. In Scala and Rust it also has the rules and `post`. |
| `types_App_Shop_Returns` | States, events, requests and answers |
| `rules_App_Shop_Returns` | The rules and `post`, only in Python |
| `test_App_Shop_Returns` | The tests, with a capital `T` in Scala |

Keep the files of one language in the same directory, next to the Lean library and proof. This layout needs v0.0.8 or later. v0.0.7 writes the types and rules into the core, and newer versions refuse those files. Generate them again in a fresh directory.

Try the same claim in each language. Passing inspection at the limit saves the amount for review. Change the first `5000` to `4999` to see the payment request.

### Python 3.10+

Put the caller next to the generated modules or add the output directory to `PYTHONPATH`. The modules import each other by name, so moving them into a package breaks the imports. Run the tests from the release directory with the standard library.

```sh
python3 -Werror -m unittest discover -s target/returns
```

```python
import App_Shop_Returns as shop

case, _ = shop.post(shop.Store(), "open", 0, 0, shop.DeskOpen(5000, 5000))
case, answers = shop.post(case, "pass", case.revision, 1, shop.InspectorPassed())
print(case.state, case.outbox)
```

### Scala 3

Compile the core and the types with the caller. The test file has its own main method. With Scala CLI, run it directly.

```sh
scala run target/returns/App_Shop_Returns.scala target/returns/types_App_Shop_Returns.scala target/returns/Test_App_Shop_Returns.scala --main-class Test_App_Shop_Returns --scalac-option -Werror
```

```scala
import App_Shop_Returns.*
import App_Shop_Returns.Event.*

@main def refund(): Unit = {
  val (opened, _) = post(Store(), "open", 0, 0, Some(DeskOpen(5000, 5000))).toOption.get
  val (next, _) = post(opened, "pass", opened.revision, 1, Some(InspectorPassed)).toOption.get
  println((next.state, next.outbox))
}
```

### Rust

Put the three generated `.rs` files beside `main.rs`. The core loads the other two. Add `num-bigint = "0.4"` to Cargo's dependencies. Cargo includes the test module only in test builds.

```sh
cargo clippy --all-targets -- -D warnings
RUSTFLAGS=-Dwarnings cargo test
```

```rust
#[path = "App_Shop_Returns.rs"]
pub mod shop;
use shop::Event::*;

fn main() -> Result<(), &'static str> {
    let mut case = shop::Store::default();
    case.post("open", 0, 0.into(), Some(DeskOpen(5000.into(), 5000.into())))?;
    case.post("pass", case.revision(), 1.into(), Some(InspectorPassed))?;
    println!("{:?} {:?}", case.state, case.outbox);
    Ok(())
}
```

### Delivery errors and business refusals

Handle input errors separately from a business refusal. Python raises `ValueError`, Scala returns `Left` and Rust returns `Err`. A refusal such as `OutOfOrder` is an answer and consumes the message ID. A duplicate ID, stale revision, backwards clock or invalid field leaves the store unchanged. Use integer minor units for prices, zero-based indices for choices and 0 or 1 for Boolean fields. Keys are nonempty strings of ASCII letters, digits and `_@.-`.

### What the tests cover

The refund suite replays `RepeatedApproval`. A manager approves the return twice. The second approval must leave a single payment in the outbox. The [handoff](../../../../examples/handoff.fox) suite wakes the process at 300000 ms and again at 300001 ms. Only the second wake should queue a human.

The [Lean interpreter](../../../../../Fox/Application/Interpret.lean) supplies the expected answers, states, requests, undo stack and next wake time. Each suite checks duplicate delivery, stale revisions and backwards time. Every number, choice and Boolean field also gets both ends of its range and the value just outside each end, one field at a time. A comparison in a rule gets values on both sides of its limit, and in a state with a deadline every message arrives once on time and once a millisecond late. Branch tests can start from an invariant-preserving snapshot selected using the saved proof. Such a test says nothing about whether a customer can reach that snapshot. A branch without a suitable sample gets no test.

Run `verify` on the core to compare all files of that language with regenerated output. Run the tests separately in the target language. Neither command needs the other two language toolchains.

### Names and types

The field names `orderId` and `order_id` stay distinct. Python and Scala expose them as written. Rust uses positional enum fields and prints the Fox names beside the types. A private Rust binding may use the field position to satisfy the compiler. Port names and message names join to form a constructor such as `DeskOpen`. The generator escapes reserved names and disambiguates collisions such as `AB.C` and `A.BC`.

Python exposes frozen dataclasses and unions of the allowed states, events and requests. Passing a state to `post` as an event or `49.5` as an amount fails strict mypy and Pyright. At run time `post` checks ranges and keys but not Python types, so convert JSON and form input to the declared types first. Python itself counts `True` as 1.

CI treats warnings in generated code as errors. It runs strict mypy and Pyright, Ruff and Python with `-Werror`, Clippy with `-D warnings` and Scala 3 with `-Werror` and unused code checks. To check the generator from a checkout with Lean and Z3, run `lake build vowfox` and then `bash tests/codegen/check.sh rust`, `scala` or `python`. The script also generates 30 random processes from fixed seeds and compares 60 random messages for each of them with the interpreter. Rust uses Cargo and Clippy. Scala uses a JDK and Maven, or an existing compiler classpath in `SCALA3_CP`. Python uses uv. Omit the target to run all three suites.

### Save a turn

Supply a unique delivery ID, expected revision and current time in milliseconds. Use `None` to wake the process. A stage change resets the timer. An update within the same stage keeps its original deadline. With [Handoff](../../../../examples/handoff.fox), a reply at 300000 ms still wins. At 300001 ms the answers are a commitment to `Queued` with `Human.Assign`, followed by a refusal of the late reply.

Save the returned store, new requests and next wake time in one transaction conditional on the old revision. Rust updates the in-memory store in place. Discard it on a failed transaction. Deliver only newly committed outbox entries, using the case key and outbox position to identify each request. Preserve order and duplicates. In the [Shopify example](../checks/recorded-cases.md#replay-a-cancellation), a late stop requires `Investigate`, `Close` and `Refund` in that order. The sample store retains message IDs and requests for the lifetime of the case.

Use `Undo` on a process that declares undo. A reversible commit saves its previous state. A refusal keeps the stack and an irreversible commit clears it. [Linked flows](flow-code.md), journals, sets, sequences and optional fields still require the Lean target. Temporal assertions run during verification. The host must meet any delivery assumptions.

### Recover and upgrade

```sh
./vowfox extract target/returns/App_Shop_Returns.rs > target/recovered.fox
./vowfox extract --against examples/refund.fox target/returns/App_Shop_Returns.scala
./vowfox extract --original --out target/original target/returns/App_Shop_Returns.proof.lean
```

The first command reads the normalized Fox text at the end of the core. It generates the core, types and rules again and compares every byte, so all of them have to be there. Keep the comments and exclude generated files from formatters. The second command also compares the result with your source. The third rebuilds and checks the certificate before restoring the original UTF-8 files, including comments and imported libraries. The filenames come from module names. Omit `--out` for the main file on stdout. Treat certificates as copies of the input data.

Commit the spec, generated files and proof together. Pin the generator version. In CI, run `verify` on each shipped native core. Keep the other generated files next to it. Passing the proof alone checks only the Lean pair. Repeating native generation leaves identical files untouched and refuses to overwrite different bytes. Use a fresh directory for a replacement. Review the [decision diff](../checks/commands.md#compare-two-policies), replay old cases and build the callers. Check [open cases](migrate.md) before switching versions. Keep old cases on the previous core if the upgrade requires a migration you have yet to validate.

[What recovery and verification establish](../../semantics/code.md#what-a-frozen-file-can-tell-you)
