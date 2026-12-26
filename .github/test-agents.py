"""Contract tests for callers that consume only stdout and the exit code."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

BIN = Path(".lake/build/bin/vow").resolve()
LIMIT = Path("examples/limit.vow")
SOURCE = LIMIT.read_text()
BROKEN = SOURCE.replace("amount < 5000", "amount <= 5000", 1)
WEAK = SOURCE.split("contracts complete")[0]


def run(*args, stdin="", code=0, cwd=None):
    process = subprocess.run([BIN, "--json", *args], input=stdin, text=True, cwd=cwd,
                             capture_output=True, timeout=90)
    rows = [json.loads(line) for line in process.stdout.splitlines()]
    assert rows and max(row["exitCode"] for row in rows) == process.returncode == code, process
    assert all(row["command"] == args[0] and isinstance(row["diagnostics"], list) for row in rows)
    return rows


def one(*args, **kwargs):
    row, = run(*args, **kwargs)
    return row


class Agents(unittest.TestCase):
    def test_errors(self):
        self.assertEqual(one("parse", "-", stdin=SOURCE)["kind"], "process")
        self.assertEqual(one("decide", code=2)["status"], "invalid")
        self.assertEqual(one("check", "-", stdin="module X", code=1)["diagnostics"][0]["code"], "syntax")
        row = one("check", "-", stdin=BROKEN, code=1)
        error, = row["diagnostics"]
        self.assertEqual((row["status"], error["code"], error["line"]), ("failed", "contract", 9))
        self.assertEqual(error["input"]["event"]["fields"], {"amount": 5000})
        self.assertEqual(error["expected"]["state"]["tag"], "Review")
        self.assertEqual(error["actual"]["state"]["tag"], "Auto")
        self.assertEqual(error["contract"], "AtLimitOrMore")
        self.assertEqual(one("check", "-", stdin=WEAK)["status"], "partial")
        error, = one("check", "--strict", "-", stdin=WEAK, code=1)["diagnostics"]
        self.assertTrue(error["report"]["coverage"]["gaps"])

    def test_scan(self):
        rows = run("check", "--strict", "examples/dispatch")
        self.assertEqual([r["kind"] for r in rows], ["flow", "process", "process"])
        self.assertEqual(rows[0]["graphs"][-1]["cases"], 2)
        source = Path("examples/dispatch/flow.vow").read_text().replace("Bench 1", "Bench 2")
        err, = one("check", "-", stdin=source, cwd="examples/dispatch", code=1)["diagnostics"]
        self.assertTrue(err["trace"])
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            self.assertEqual(one("check", root, code=1)["status"], "failed")
            (root / "nested").mkdir()
            (root / "nested/bad.vow").write_text("module")
            (root / "ok.vow").write_text(SOURCE)
            (root / "bad_encoding.vow").write_bytes(b"\xff")
            (root / "link").symlink_to(root)
            rows = run("check", "--strict", root, code=1)
            self.assertEqual([r["status"] for r in rows], ["failed", "failed", "ok"])

    def test_numeric_limit(self):
        src = Path("examples/advanced/checkout.vow").read_text()
        single = one("check", "-", stdin=src, cwd="examples/advanced")
        self.assertEqual(single["graphs"], [{"cases": 1, "configurations": 5}])
        pair = Path("examples/advanced/paired-checkout.vow").read_text()
        result = one("check", "--strict", "-", stdin=pair, cwd="examples/advanced")
        self.assertEqual(result["graphs"], [{"cases": 1, "configurations": 61}])

        # Another cart can act before the first reaches review.
        wrong = pair.replace("AF(Cart.Review)", "AX(Cart.Review)")
        result = one("check", "-", stdin=wrong, cwd="examples/advanced", code=1)
        issue, = result["diagnostics"]
        self.assertEqual(issue["code"], "flow")
        self.assertIn("+1800001 ms Cart.after", issue["trace"][-1])
        self.assertIn("Second.fresh", issue["notes"][-1])

        multiple = pair.replace("check possible(Cart.Held and Second.Held)", "check 2 cases AX(AX(deadlock))")
        result = one("check", "-", stdin=multiple, cwd="examples/advanced", code=3)
        self.assertEqual(result["status"], "inconclusive")
        issue, = result["diagnostics"]
        self.assertEqual((issue["code"], issue["line"]), ("budget", 7))
        self.assertEqual(issue["budget"], dict(search="explicit", resource="fieldValues",
                         endpoint="Second.Checkout.Paid", field="amount", count=99999, limit=2048))
        self.assertIn("numeric partitioning requires one case after cutoff", issue["notes"])

    def test_numeric_constraints(self):
        pair = Path("examples/advanced/paired-checkout.vow").read_text()

        def insert(statement, code):
            src = pair.replace("  accept Cart.Shop.Hold", statement + "\n  accept Cart.Shop.Hold")
            issue, = one("check", "-", stdin=src, cwd="examples/advanced", code=code)["diagnostics"]
            return issue

        forbidden = insert("  avoid Cart.Held and Second.Held", 1)
        self.assertIn("forbidden combination", forbidden["message"])
        self.assertIn("Second.Shop.Hold", forbidden["notes"][0])
        self.assertIn("Cart.Shop.Hold", forbidden["notes"][0])

        third = insert("  use Shop.Checkout as Last finish Shipping | Review\n  accept Last.Shop.Hold", 3)
        self.assertEqual(third["code"], "budget")
        self.assertIn("numeric partitioning requires a finite clock plan without clock zones", third["notes"])

    def test_search_budgets(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            def stop(source):
                result = one("check", "-", stdin=source, cwd=root, code=3)
                self.assertEqual(result["status"], "inconclusive")
                issue, = result["diagnostics"]
                self.assertEqual(issue["code"], "budget")
                return issue["line"], issue["budget"], issue["notes"]

            watch = root / "watch.vow"
            watch.write_text("""module Watch
key K
type Amount = Int[1..50]
source S = Begin(n: Amount, m: Amount)
process P by K {
  state Done
  start S.Begin(n, m) -> Done
  otherwise reject Bad
}""")
            pair = """flow Pair {
  use Watch as Left finish Done
  use Watch as Right finish Done
  accept Left.S.Begin
  check AF(finished)
}"""
            line, budget, notes = stop(pair)
            self.assertEqual((line, budget["endpoint"], budget["field"]), (4, "Left.S.Begin", "m"))
            self.assertEqual((budget["resource"], budget["count"], budget["limit"]), ("payloads", 2500, 2048))
            self.assertEqual(budget["factors"], {"n": 50, "m": 50})
            self.assertIn("numeric flow partition requires at most one key and one bounded number in S.Begin", notes)
            # The first row fits. Once a key is live, matching it and
            # submitting another key must be counted separately.
            watch.write_text("""module Watch
key Ticket
type Amount = Int[1..1025]
source S = Ask(id: Ticket) | Begin(id: Ticket, amount: Amount)
process Payment by Ticket {
  state Due(id: Ticket) | Done
  start S.Ask(id) -> Due(id)
  in Due(id) {
    on S.Begin {
      matching id else -> reject Wrong
      -> Done
    }
  }
  otherwise reject Bad
}""")
            live = pair.replace("  check AF(finished)", "  accept Left.S.Ask\n  check possible(Left.Done)")
            self.assertEqual(one("check", "-", stdin=live, cwd=root)["graphs"][0]["configurations"], 3)
            line, budget, notes = stop(live.replace("possible(Left.Done)", "2 cases AX(AX(deadlock))"))
            self.assertEqual((line, budget["count"]), (4, 2050))
            self.assertEqual(budget["factors"], {"amount": 1025, "key patterns": 2})
            self.assertIn("Left.S.Ask", notes[1])
            watch.write_text("""module Watch
key K
type Amount = Int[1..2000]
source S = Begin(n: Amount)
process P by K {
  state Done(n: Amount)
  start S.Begin(n) -> Done(n)
  otherwise reject Bad
}""")
            reduced = pair.replace("AF(finished)", "possible(Left.Done)")
            self.assertEqual(one("check", "-", stdin=reduced, cwd=root)["graphs"][0]["configurations"], 2)
            line, budget, notes = stop(pair.replace("  check", "  offer Left.S.Begin(n = 1) check"))
            self.assertEqual(line, 5)
            self.assertEqual(budget, dict(search="explicit", resource="configurations",
                                          count=2001, limit=2000, slots=1))
            self.assertIn("fresh ->", notes[0])
            line, budget, _ = stop(pair.replace("check AF(finished)", "check 1000000 cases AX(AX(deadlock))"))
            self.assertEqual((line, budget["resource"], budget["count"]), (5, "participantRecords", 2000000))

            (root / "handoff.vow").write_text(Path("examples/handoff.vow").read_text())
            clocks = """flow Wait {
  use Help.Handoff as A finish Done | Queued
  use Help.Handoff as B finish Done | Queued
  use Help.Handoff as C finish Done | Queued
  accept A.Desk.Ask
  accept B.Desk.Ask
  accept C.Desk.Ask
  check 513 cases AX(AX(deadlock))
}"""
            line, budget, _ = stop(clocks)
            self.assertEqual(line, 8)
            self.assertEqual(budget, dict(search="zones", resource="predecessorSlots",
                                          count=513**2, limit=512**2, slots=513))

            # The solver reports one stop condition for both fixed point
            # bounds. Keep the outcome inconclusive and expose both.
            (root / "counter.vow").write_text("""module Count
key Task
type Step = Int[1..66]
source S = Begin | Next
process Work by Task {
  state Counting(n: Step) | Done
  start S.Begin -> Counting(n = 1)
  in Counting(n) {
    on S.Next {
      when n < 66 -> Counting(n = n + 1)
      else -> Done
    }
    after 1min -> Done
  }
  otherwise reject Bad
}""")
            line, budget, _ = stop("""flow Wait {
  use Count as A finish Done
  use Help.Handoff as B finish Queued
  use Help.Handoff as C finish Queued
  accept A.S.Begin
  accept A.S.Next
  accept B.Desk.Ask
  accept C.Desk.Ask
  check AF(A.Done)
}""")
            self.assertEqual((line, budget["search"], budget["resource"]), (9, "zones", "assertion"))
            self.assertEqual((budget["roundLimit"], budget["extraLimit"]), (64, 4096))
            self.assertGreater(budget["controls"], 0)
            self.assertNotIn("count", budget)

    def test_shared_line(self):
        with tempfile.TemporaryDirectory() as folder:
            policy = Path(folder) / "inline.vow"
            policy.write_text(SOURCE.replace("-> Auto\n    else", "-> Auto else"))
            result = one("replay", "--coverage", "--exact", policy, "examples/replay/limit.json",
                         "examples/replay/limit.jsonl")
            self.assertEqual([(h["line"], h["kind"], h["index"]) for h in result["branchCoverage"]["hits"]],
                             [(9, "when", 1), (9, "else", 2)])

    def test_diff(self):
        def compare(source, code=1):
            return one("diff", LIMIT, "-", stdin=source, code=code)
        self.assertEqual(compare("\n" + SOURCE, 0)["status"], "unchanged")
        self.assertEqual(compare(SOURCE.replace("< 5000 ->", "<= 4999 ->"), 0)["changes"], [])
        changes = compare(SOURCE.replace("< 5000", "<= 5000").replace(">= 5000", "> 5000"))
        self.assertEqual(changes["status"], "changed")
        prior, = [c for c in changes["changes"] if c["kind"] == "prior_contract"]
        self.assertEqual(prior["contract"], "AtLimitOrMore")
        self.assertEqual(prior["input"]["event"]["fields"]["amount"], 5000)
        self.assertIn("weaker_coverage", {c["kind"] for c in compare(WEAK)["changes"]})
        self.assertIn("schema", {c["kind"] for c in compare(SOURCE.replace("50000", "60000"))["changes"]})
        self.assertEqual(compare(BROKEN)["status"], "failed")
        file = Path("examples/handoff.vow")
        later = file.read_text().replace("5min", "10min")
        changes = one("diff", file, "-", stdin=later, code=1)["changes"]
        self.assertTrue(any(c.get("afterMs") == 600000 for c in changes))

    def test_turn(self):
        def turn(code=0, **kwargs):
            return one("decide", "examples/handoff.vow", "--input", "-", code=code,
                       stdin=json.dumps(dict(state="Waiting", **kwargs)))
        self.assertEqual(turn(event="wake", ageMs=300000)["wakeInMs"], 1)
        self.assertEqual(turn(event="AI.Answer", ageMs=300000)["state"], "Done")
        late = turn(event="AI.Answer", ageMs=300001)
        self.assertEqual([a["decision"] for a in late["answers"]], ["commit", "reject"])
        self.assertEqual((late["state"], late["reason"]), ("Queued", "Closed"))
        self.assertEqual(late["requests"], [{"fields": {}, "port": "Human.Assign"}])
        turn(event="AI.Answer", code=1)
        turn(event="after", ageMs=42, code=1)
        turn(event="AI.Answer", ageMs=42, unexpected=True, code=1)
        event = {"port": "Shop.Paid", "fields": {"order": "A", "amount": "42.00"}}
        args = ("decide", "examples/replay/fulfillment.vow", "--input", "-")
        request = json.dumps({"state": "fresh", "event": event})
        result = one(*args, stdin=request)
        self.assertEqual(result["fields"]["amount"], "42.00")
        self.assertEqual(result["requests"][0]["fields"], {"order": "A"})
        one(*args, stdin=request.replace("42.00", "42.0"), code=1)

    def test_batch_and_explanations(self):
        args = ("decide", "examples/handoff.vow", "--input", "-")
        def row(age, event="AI.Answer"):
            return json.dumps(dict(state="Waiting", ageMs=age, event=event))
        requests = [row(300000), "{broken", row(300001), row(1, "wake"), row(300001, "wake")]
        results = run(*args, "--batch", "--explain", stdin="\n".join(requests), code=1)
        self.assertEqual([x["inputLine"] for x in results], [1, 2, 3, 4, 5])
        ontime, bad, late, idle, wake = results
        self.assertEqual(bad["status"], "failed")
        self.assertEqual(ontime["explanations"][0]["contracts"][0]["name"], "Reply")
        self.assertEqual(ontime["state"], "Done")
        self.assertEqual(idle["explanations"], [])
        self.assertEqual(wake["explanations"], late["explanations"][:1])
        self.assertEqual([(x["state"], x["event"], x["kind"], x["line"]) for x in late["explanations"]],
                         [("Waiting", "after", "expiry", 13), ("Queued", "AI.Answer", "process default", 15)])
        self.assertEqual([x["contracts"][0]["line"] for x in late["explanations"]], [22, 18])
        self.assertEqual(late["explanations"][0]["deadlineMs"], 300000)
        baseline = one(*args, stdin=requests[2])
        self.assertEqual(baseline, {k: v for k, v in late.items() if k not in ("inputLine", "explanations")})
        one(*args, "--batch", code=1)
        one(*args, "--batch", "--batch", code=2)
        one("decide", "--batch", "-", "--input", "-", code=2)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "in.jsonl"
            path.write_text(requests[0] + "\n" + requests[2] + "\n")
            rows = run("decide", "--batch", args[1], "--input", path)
            self.assertEqual([r["state"] for r in rows], ["Done", "Queued"])
            problem = one("decide", "--batch", "-", "--input", path, stdin=WEAK, code=1)
            self.assertNotIn("inputLine", problem)
            self.assertEqual(problem["diagnostics"][0]["code"], "coverage")

    def test_branch_origin(self):
        draft = dict(state="Draft", fields={"limit": 50, "used": 3})
        rows = [dict(draft, event=dict(port="Owner.Reserve", fields={"units": n})) for n in (0, 1, 50)]
        rows.append(dict(draft, event="undo"))
        results = run("decide", "--batch", "--explain", "examples/budget.vow", "--input", "-",
                      stdin="\n".join(map(json.dumps, rows)))
        self.assertEqual([r["explanations"][0]["kind"] for r in results], ["require", "when", "else", "undo"])
        self.assertEqual(results[-1]["reason"], "NothingToUndo")
        self.assertNotIn("line", results[-1]["explanations"][0])

    def test_wrong_order(self):
        # The case mapping rejects mismatched keys before these branches can run.
        file = "examples/replay/fulfillment.vow"
        replay = one("replay", "--coverage", "--exact", file, "examples/replay/fulfillment.json",
                     "examples/replay/fulfillment.jsonl")
        c = replay["branchCoverage"]
        self.assertEqual((c["covered"], c["total"]), (22, 27))
        rows = []
        for state in ("Packing", "Cancelling", "AwaitingShipment", "Review", "Refunding"):
            fields = {"order": "Private"}
            event = {"port": "Depot.Shipped", "fields": {"order": "Other"}}
            if state != "AwaitingShipment":
                fields["amount"] = "42.00"
                if state != "Refunding":
                    fields["attempt"] = 2
            if state == "Refunding":
                event = {"port": "Bank.Refunded", "fields": {"order": "Other", "amount": "42.00"}}
            rows.append(dict(state=state, ageMs=0, fields=fields, event=event))
        results = run("decide", "--batch", "--explain", file, "--input", "-", stdin="\n".join(map(json.dumps, rows)))
        def identity(branch):
            return branch["state"], branch["event"], branch["index"]
        self.assertCountEqual([identity(b) for b in c["missed"]], [identity(r["explanations"][0]) for r in results])
        for r in results:
            self.assertEqual((r["reason"], r["requests"]), ("WrongOrder", []))
            self.assertEqual(r["explanations"][0]["kind"], "matching")
            self.assertNotIn("Private", json.dumps(r["explanations"]))

    def test_branch_coverage(self):
        args = ("replay", "--coverage", "--exact", "examples/handoff.vow", "examples/replay/handoff.json")
        log = Path("examples/replay/handoff.jsonl")
        complete = one(*args, log)
        coverage = complete["branchCoverage"]
        self.assertEqual((coverage["covered"], coverage["total"], coverage["missed"]), (4, 4, []))
        self.assertEqual([x["line"] for x in coverage["defaults"]], [15])
        self.assertEqual(complete["duplicates"], 1)
        partial = one("replay", "--coverage", "--exact", "examples/printing.vow",
                      "examples/replay/printing.json", "examples/replay/printing.jsonl")["branchCoverage"]
        self.assertEqual((partial["covered"], partial["total"]), (3, 6))
        self.assertEqual([x["line"] for x in partial["missed"]], [17, 19, 22])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "test.jsonl"
            ontime, late, _, unsure = map(json.loads, log.read_text().splitlines())
            # Wrong work after a retry. The event index includes the retry even though the trace omits it.
            bad = dict(unsure, weight=3)
            bad["events"].append(dict(late["events"][1], requests=[dict(port="Human.Assign")]))
            path.write_text(json.dumps(ontime) + "\n" + json.dumps(bad))
            result = one(*args, path, code=1)
            self.assertEqual((result["matched"], result["disagreed"]), (1, 3))
            issue, = result["reasons"]
            self.assertEqual((issue["logLine"], issue["event"], len(issue["trace"])), (2, 4, 3))
            c = result["branchCoverage"]
            self.assertEqual([x["line"] for x in c["hits"]], [9, 11])
            self.assertEqual([x["line"] for x in c["missed"]], [12, 13])
            self.assertFalse(c["defaults"])

    def test_linked_coverage(self):
        args = ("replay", "--exact", "--coverage", "examples/dispatch/flow.vow", "examples/replay/dispatch.json")
        log = Path("examples/replay/dispatch.jsonl")
        report = one(*args, log)["branchCoverage"]
        self.assertEqual((report["covered"], report["total"], report["committedBatches"]), (4, 4, 4))
        self.assertEqual(report["blocked"], {"capacity": 1, "refusal": 1, "finished": 0})
        pack = report["participants"]["Pack"]
        self.assertEqual([x["line"] for x in pack["commits"]], [9, 13])
        self.assertEqual([x["line"] for x in pack["refusals"]], [12])
        self.assertEqual([x["line"] for x in pack["rolledBack"]], [9])
        cart = one("replay", "--coverage", "--exact", "examples/advanced/checkout.vow",
                   "examples/replay/checkout.json", "examples/replay/checkout.jsonl")["branchCoverage"]
        self.assertEqual((cart["covered"], cart["total"]), (4, 10))
        self.assertIn("expiry", [b["kind"] for b in cart["participants"]["Cart"]["hits"]])
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / "scenarios.jsonl"
            raw = json.loads(log.read_text())
            events = raw["events"]
            closed = dict(events[0], outcome="blocked", states=events[0]["states"])
            path.write_text(json.dumps(dict(raw, events=[events[0], closed])))
            result = one(*args, path)["branchCoverage"]
            self.assertEqual((result["blocked"]["finished"], result["covered"]), (1, 2))
            raw["events"][-1]["requests"] = []
            path.write_text(json.dumps(raw))
            bad = one(*args, path, code=1)["branchCoverage"]
            self.assertEqual((bad["covered"], bad["committedBatches"], sum(bad["blocked"].values())), (0, 0, 0))
            # Separate aliases of the same process compete for one slot.
            # Only the first alias commits. The second has a proposal but no hit.
            (root / "limit.vow").write_text(SOURCE)
            policy = root / "both.vow"
            policy.write_text("""flow Both {
  use Shop.Limit as First finish Review
  use Shop.Limit as Second finish Review
  capacity Desk 1 when First.Auto | Second.Auto
  offer First.Desk.Request(amount = 1)
  offer Second.Desk.Request(amount = 1)
  check possible(First.Auto)
}""")
            mapping = root / "map.json"
            mapping.write_text(json.dumps({"events": [{"label": a, "port": a + ".Desk.Request"}
                                                       for a in ("First", "Second")]}))
            path.write_text(json.dumps(dict(key="one", cases=1, events=[
                dict(case=1, afterMs=0, name=a, fields={"amount": 1}, outcome=o, requests=[],
                     states={"First": "Auto", "Second": "fresh"})
                for a, o in [("First", "commit"), ("Second", "blocked")]])))
            result = one("replay", "--coverage", "--exact", policy, mapping, path)["branchCoverage"]
            second = result["participants"]["Second"]
            self.assertEqual((second["covered"], len(second["rolledBack"]), second["total"]), (0, 1, 2))

    def check_bundle(self, dest, result, flags):
        manifest = json.loads((dest / "manifest.json").read_text())
        self.assertEqual(manifest["cases"], result["repro"]["cases"])
        self.assertEqual(manifest["redactedKeys"], result["repro"]["redactedKeys"])
        self.assertEqual(manifest["command"], f"vow replay{flags} model.vow mapping.json failures.jsonl")
        again = one(*manifest["command"].split()[1:], cwd=dest, code=1)
        self.assertEqual((again["matched"], again["excluded"]), (0, 0))
        self.assertEqual(sorted(r["event"] for r in again["reasons"]),
                         sorted(len(r["keptEvents"]) for r in manifest["cases"]))
        return [json.loads(row) for row in (dest / "failures.jsonl").read_text().splitlines()]

    def test_repro(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            out = root / "invoices"
            inputs = [f"examples/replay/invoices.{ext}" for ext in ("vow", "json", "jsonl")]
            args = ("replay", "--strict", "--repro", out, "--redact", *inputs)
            result = one(*args, code=1)
            rows = self.check_bundle(out, result, " --strict")
            self.assertEqual([r["weight"] for r in rows], [14, 3])
            self.assertEqual([r["originalLine"] for r in result["repro"]["cases"]], [3, 4])
            self.assertTrue(all(c["oneMinimal"] and c["keptEvents"] == [1, 2] for c in result["repro"]["cases"]))
            self.assertFalse({"ICG", "GCI"} & {r["key"] for r in rows})
            self.assertEqual((out / "mapping.json").read_bytes(), Path(inputs[1]).read_bytes())
            (out / "manifest.json").write_text("keep")
            one(*args, code=1)
            self.assertEqual((out / "manifest.json").read_text(), "keep")
            one("replay", "--redact", *inputs, code=2)
            one("replay", "--repro", out, "--out", root, *inputs, code=2)
            dest = root / "empty"
            log = root / "log.jsonl"
            lines = Path(inputs[-1]).read_text().splitlines()
            log.write_text(lines[0])
            self.assertNotIn("repro", one("replay", "--repro", dest, *inputs[:2], log))
            log.write_text(lines[-1] + "\n{")
            one("replay", "--repro", dest, *inputs[:2], log, code=1)
            self.assertFalse(dest.exists())

    def test_repro_retries(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            log = root / "log.jsonl"
            out = root / "orders"
            row = json.loads(Path("examples/replay/orders.jsonl").read_text().splitlines()[1])
            paid, second = row["events"]
            paid["delivery"] = "K1_1"
            row["events"] = [paid, dict(paid, requests=[]), second, dict(second, atMs=2)]
            log.write_text(json.dumps(row))
            result = one("replay", "--repro", out, "--redact", "examples/replay/orders.vow",
                         "examples/replay/orders.json", log, code=1)
            case, = result["repro"]["cases"]
            self.assertEqual((case["originalEvent"], case["keptEvents"]), (3, [1, 3]))
            self.assertTrue(case["oneMinimal"])
            record, = self.check_bundle(out, result, "")
            a, b = record["events"]
            self.assertNotIn(record["key"], {"O2", "K1_1"})
            self.assertEqual(a["fields"]["order"], record["key"])
            self.assertEqual(a["fields"], a["requests"][0]["fields"])
            self.assertNotEqual(a["delivery"], b["delivery"])
            self.assertNotIn(a["delivery"], {"K1_1", "c"})
            # A duplicate that issued work must still be a duplicate after trimming.
            row["events"] = [paid, paid]
            log.write_text(json.dumps(row))
            out = root / "duplicates"
            result = one("replay", "--repro", out, "--redact", "examples/replay/orders.vow",
                         "examples/replay/orders.json", log, code=1)
            record, = self.check_bundle(out, result, "")
            self.assertEqual(record["events"][0]["delivery"], record["events"][1]["delivery"])

    def test_repro_timers_and_receipts(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            log = root / "log.jsonl"
            out = root / "timeout"
            row = json.loads(Path("examples/replay/handoff.jsonl").read_text().splitlines()[2])
            row["events"][-1]["requests"] = []
            log.write_text(json.dumps(row))
            result = one("replay", "--exact", "--repro", out, "examples/handoff.vow",
                         "examples/replay/handoff.json", log, code=1)
            record, = self.check_bundle(out, result, " --exact")
            self.assertEqual([e["atMs"] for e in record["events"]], [0, 300001])
            self.assertEqual(record["key"], "silence")
            out = root / "journal"
            row = json.loads(Path("examples/replay/printing.jsonl").read_text())
            row["events"][6]["outcome"] = "Printing"
            log.write_text(json.dumps(row))
            result = one("replay", "--exact", "--repro", out, "--redact", "examples/printing.vow",
                         "examples/replay/printing.json", log, code=1)
            record, = self.check_bundle(out, result, " --exact")
            start, count, fix, duplicate = record["events"]
            self.assertEqual(start["fields"]["job"], record["key"])
            self.assertEqual(count["id"], fix["fields"]["receipt"])
            self.assertNotEqual(count["id"], "a")
            self.assertEqual(fix["id"], duplicate["id"])
            self.assertEqual(fix["fields"]["actor"], "Press")

    def test_repro_budget(self):
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder) / "log.jsonl"
            out = Path(folder) / "bundle"
            rows = [dict(name="opened", atMs=0, fields={"limit": 500}, requests=[])]
            rows.extend(dict(name="reserved", atMs=i, fields={"units": 1}, outcome="Draft", requests=[])
                        for i in range(1, 151))
            rows.append(dict(name="published", atMs=151, requests=[]))
            log.write_text(json.dumps(dict(key="z", events=rows)))
            result = one("replay", "--exact", "--repro", out, "examples/budget.vow",
                         "examples/replay/budget.json", log, code=1)
            case, = result["repro"]["cases"]
            self.assertEqual((case["attempts"], case["oneMinimal"]), (128, False))
            record, = self.check_bundle(out, result, " --exact")
            self.assertEqual(record["events"], rows)

    def test_repro_refund(self):
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder) / "log.jsonl"
            out = Path(folder) / "bundle"
            rows = Path("examples/replay/fulfillment.jsonl").read_text().splitlines()
            row = next(r for r in rows if json.loads(r)["key"] == "B")
            payment = '"port":"Payments.Refund","fields":{"order":"B","amount":19.99}'
            log.write_text(row.replace(payment, payment.replace("19.99", "19.98")))
            result = one("replay", "--exact", "--repro", out, "--redact", "examples/replay/fulfillment.vow",
                         "examples/replay/fulfillment.json", log, code=1)
            record, = self.check_bundle(out, result, " --exact")
            self.assertEqual(record["events"][0]["fields"]["amount"], 19.99)
            self.assertEqual(record["events"][-1]["requests"][0]["fields"]["amount"], 19.98)
            self.assertEqual(result["repro"]["cases"][0]["keptEvents"], [1, 2, 4, 5])

    def test_flow_repro(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            log = root / "log.jsonl"
            source = Path("examples/replay/dispatch.jsonl").read_text()
            for index, cause, kept in [(1, "capacity Bench", [1, 2]), (2, "refusal WrongParcel", [1, 3])]:
                out = root / str(index)
                row = json.loads(source)
                row["events"][index]["outcome"] = "commit"
                log.write_text(json.dumps(row))
                result = one("replay", "--exact", "--coverage", "--repro", out, "--redact",
                             "examples/dispatch/flow.vow", "examples/replay/dispatch.json", log, code=1)
                self.assertIn(cause, result["reasons"][0]["message"])
                self.assertEqual(result["branchCoverage"]["covered"], 0)
                self.assertEqual(result["repro"]["cases"][0]["keptEvents"], kept)
                self.assertEqual(len(list(out.glob("dependency*.vow"))), 3)
                record, = self.check_bundle(out, result, " --exact")
                self.assertEqual(record["cases"], 2)
                self.assertNotIn(record["events"][0]["fields"]["parcel"], {"A", "B"})
            out = root / "checkout"
            source = Path("examples/replay/checkout.jsonl").read_text().splitlines()[1]
            # Pending keeps the timer running. The second pending event
            # has the wrong session and its delay must not be added.
            flow = Path("examples/advanced/checkout.vow").read_text().split("  check")[0]
            (root / "checkout.vow").write_text(flow + "  accept Cart.Checkout.Pending\n  check possible(Cart.Review)\n}")
            (root / "stripe.vow").write_bytes(Path("examples/advanced/stripe.vow").read_bytes())
            mapping = json.loads(Path("examples/replay/checkout.json").read_text())
            mapping["events"].append(dict(label="pending", port="Cart.Checkout.Pending"))
            (root / "map.json").write_text(json.dumps(mapping))
            def pending(session, delay, outcome):
                return json.dumps(dict(case=1, afterMs=delay, name="pending", fields={"session": session},
                                       outcome=outcome, states={"Cart": "Held"}, requests=[]))
            replacement = ",".join([pending("S2", 600001, "commit"), pending("S1", 900001, "blocked"),
                                    '{"case":1,"afterMs":1200000'])
            source = source.replace('{"case":1,"afterMs":1800001', replacement)
            log.write_text(source.replace('"Cart":"Review"', '"Cart":"Shipping"'))
            result = one("replay", "--exact", "--repro", out, "--redact", root / "checkout.vow",
                         root / "map.json", log, code=1)
            record, = self.check_bundle(out, result, " --exact")
            self.assertEqual(result["repro"]["cases"][0]["keptEvents"], [1, 4, 5])
            self.assertEqual([e["afterMs"] for e in record["events"]], [0, 1800001, 0])
            self.assertEqual((out / "failures.jsonl").read_text().count("42.00"), 3)
            self.assertEqual(record["events"][0]["fields"]["session"],
                             record["events"][-1]["requests"][0]["fields"]["session"])

    def test_exact_replay(self):
        def replay(file, name, count):
            result = one("replay", "--exact", file, f"examples/replay/{name}.json",
                         f"examples/replay/{name}.jsonl")
            self.assertEqual((result["matched"], result["excluded"]), (count, 0))
        replay(LIMIT, "limit", 3)
        replay("examples/budget.vow", "budget", 1)
        replay("examples/printing.vow", "printing", 1)
        replay("examples/handoff.vow", "handoff", 4)
        replay("examples/replay/fulfillment.vow", "fulfillment", 9)
        replay("examples/dispatch/flow.vow", "dispatch", 1)
        replay("examples/advanced/checkout.vow", "checkout", 2)

    def test_reject_incomplete_observations(self):
        with tempfile.TemporaryDirectory() as folder:
            cfg = Path(folder) / "map.json"
            log = Path(folder) / "events.jsonl"
            args = ("replay", "--exact", LIMIT, cfg, log)
            cfg.write_text(Path("examples/replay/limit.json").read_text())
            log.write_text("")
            self.assertEqual(one(*args, code=3)["status"], "inconclusive")
            original = Path("examples/replay/limit.jsonl").read_text()
            for omitted in (',"requests":[]', ',"outcome":"Auto"'):
                log.write_text(original.replace(omitted, "", 1))
                one(*args, code=1)
            log.write_text(original.replace('"Auto"', '"Review"'))
            self.assertEqual(one(*args, code=1)["disagreed"], 1)
            cfg.write_text(cfg.read_text().replace("recorded", "commit"))
            log.write_text(original)
            one(*args, code=1)
            args = ("replay", "--exact", "examples/dispatch/flow.vow", cfg, log)
            cfg.write_text(Path("examples/replay/dispatch.json").read_text())
            raw = json.loads(Path("examples/replay/dispatch.jsonl").read_text())
            partial = json.loads(json.dumps(raw))
            del partial["events"][0]["requests"]
            del partial["events"][1]["states"]
            log.write_text(json.dumps(partial))
            report = one("replay", *args[2:])
            self.assertEqual((report["status"], report["missingRequests"], report["incompleteEvents"]),
                             ("partial", 1, 2))
            one(*args, code=1)
            raw["events"][-1]["requests"] = []
            log.write_text(json.dumps(raw))
            issue, = one(*args, code=1)["reasons"]
            self.assertEqual((issue["logLine"], issue["event"]), (1, len(raw["events"])))
            self.assertTrue(issue["trace"])
            del raw["events"][0]["states"]
            log.write_text(json.dumps(raw))
            one(*args, code=1)

    def test_certificate(self):
        with tempfile.TemporaryDirectory() as folder:
            result = one("prove", "--out", folder, LIMIT)
            self.assertEqual((result["status"], result["certified"]), ("proved", True))
            self.assertTrue(one("verify", LIMIT, Path(folder) / "Shop_Limit.lean")["certified"])


if __name__ == "__main__":
    unittest.main()
