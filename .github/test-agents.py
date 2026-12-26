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

    def test_exact_replay(self):
        def replay(file, name, count):
            result = one("replay", "--exact", file, f"examples/replay/{name}.json",
                         f"examples/replay/{name}.jsonl")
            self.assertEqual((result["matched"], result["excluded"]), (count, 0))
        replay(LIMIT, "limit", 3)
        replay("examples/handoff.vow", "handoff", 4)
        replay("examples/replay/fulfillment.vow", "fulfillment", 8)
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
            self.assertTrue(one(*args, code=1)["reasons"][0]["trace"])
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
