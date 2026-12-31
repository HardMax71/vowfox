"""Cross-check clearance sensitivity through the actual history command.

With three independent call intervals, group by the complete set of feasible
orders. The policy has no timers and the hypothesis tests only commits.
No case identifiers, dates or individual durations leave this script.
"""
from collections import Counter
from datetime import datetime
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys

from purchasing import REVERSED, read

HERE = Path(__file__).parent
PORT = {"C": "Invoice.Clear", "G": "Goods.Record", "I": "Invoice.Enter"}
ALL = tuple("".join(p) for p in permutations("CGI"))


def orders(times, r):
    # Assign the earliest possible time at each step. Delaying a chosen
    # prefix can never make an otherwise impossible next call earlier.
    def feasible(order):
        last = 0
        for code in order:
            last = max(last, times[code] - r)
            if last > times[code] + r:
                return False
        return True
    return tuple(p for p in ALL if feasible(p))


def history(times, r):
    return {"initial": dict(state="fresh", fields={}, stack=[], ageMs=0),
            "calls": [dict(id=k, event=port, fromMs=times[k]-r, toMs=times[k]+r,
                           confirmed={"decision": "commit"}) for k, port in PORT.items()]}


def invoke(cli, data):
    proc = subprocess.run([cli, "replay", "--history", "docs/examples/replay/invoices.fox", "-", "--json"],
                          input=json.dumps(data), text=True, capture_output=True, timeout=120)
    assert proc.returncode in (0, 1), proc.stderr[:180]
    return json.loads(proc.stdout)


def check(reply, times, r, possible):
    clears = [p.endswith("C") for p in possible]
    assert (reply["possible"], reply["universal"]) == (any(clears), all(clears))
    for label, required in [("matching", any(clears)), ("contrary", not all(clears))]:
        witness = reply[label]
        assert bool(witness) == required
        if not witness:
            continue
        order = "".join(s["id"] for s in witness)
        assert order in possible and order.endswith("C") == (label == "matching")
        at = [s["atMs"] for s in witness]
        assert at == sorted(at) and all(abs(times[k] - t) <= r for k, t in zip(order, at, strict=True))
        assert all(s["reply"]["decision"] == "commit" for s in witness) == (label == "matching")
    return {"consistent": "every", "ambiguous": "some", "inconsistent": "none"}[reply["status"]]


def main(path, cli):
    reference = json.loads((HERE / "sensitivity.json").read_text())
    counts = {int(r): Counter() for r in reference}
    classes, sample = {}, []
    for _, events, extra in read(path):
        if sorted(k for _, k in events) != ["C", "G", "I"] or REVERSED & extra:
            continue
        stamps = {k: datetime.fromisoformat(t) for t, k in events}
        base = min(stamps.values())
        offsets = {k: (t-base).days * 86400000 + (t-base).seconds * 1000 + (t-base).microseconds // 1000
                   for k, t in stamps.items()}
        for r, group in counts.items():
            times = {k: t+r for k, t in offsets.items()}
            key = orders(times, r)
            group[key] += 1
            if key not in classes:
                classes[key] = check(invoke(cli, history(times, r)), times, r, key)
            if r == 86400000 and len(sample) < 341:
                sample.append((times, r, key))

    result = {}
    for r, group in counts.items():
        by_reply = Counter()
        for key, n in group.items():
            by_reply[classes[key]] += n
        assert by_reply == Counter(reference[str(r)]), (r, by_reply)
        result[r] = {" ".join(k): group[k] for k in sorted(group)}
    # Treat only the three-event projections as independent. The first
    # 341 eligible lines consume 1,023 calls. Keep the two clock domains
    # of different lines separate even if identifiers coincide.
    batch = invoke(cli, {"cases": [dict(history(t, r), caseId=str(i))
                                   for i, (t, r, _) in enumerate(sample)]})
    summary = Counter()
    for i, (row, args) in enumerate(zip(batch["cases"], sample, strict=True)):
        assert row["caseId"] == str(i)
        summary[check(row, *args)] += 1
    assert (batch["possible"], batch["universal"]) == (not summary["none"], summary["every"] == len(sample))
    print(json.dumps({"classes": len(classes), "byRadiusMs": result, "independentDay": summary}, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
