"""Cross-check the chapter's transition table and history invariant on Vowfox v0.2.0.

This transcription is independent of the experiment in check.py. All cases
are synthetic. The CLI reports work requests and never dispatches them.
"""
import argparse
from collections import deque
from itertools import product
import json
from pathlib import Path
import subprocess

LAB = Path(__file__).resolve().parents[2] / "expressibility" / "lab" / "compact"
EVENTS = ("Day", "Determine", "Info", "Fee", "InfoReply", "FeeReply")
FRESH = ("fresh", 0)
MET, MISS = ("Met", 0), ("Miss", 0)
RECORDS = [FRESH, *product("ABIFG", range(1, 21)), MET, MISS]
PHASES = {
    "Fee": {"A": "F", "B": "G"},
    "FeeReply": {"F": "A", "G": "B"},
    "Info": {"A": "I"},
    "InfoReply": {"I": "B"},
}


def prescribed(record, event):
    """Return the work name or None for refusal, and the next saved record."""
    phase, left = ("A", 20) if record == FRESH else record
    if record in (MET, MISS):
        return phase, record
    if event == "Day":
        if phase in "FIG":
            return "Paused", record
        if left == 1:
            return "Exhausted", MISS
        return "Tick", (phase, left - 1)
    if event == "Determine" and phase in "AB":
        return "Timely", MET
    target = PHASES.get(event, {}).get(phase)
    if target is not None:
        return "Accepted", (target, left)
    return None, record


def saved(record):
    phase, left = record
    return {"state": phase, "fields": {"left": left} if left else {}}


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def compare(cli):
    cases = list(product(RECORDS, EVENTS))
    batch = "".join(json.dumps(dict(saved(s), ageMs=0, event="Input." + e)) + "\n"
                    for s, e in cases)
    run = subprocess.run([cli, "decide", "clock.fox", "--batch", "--input", "-"],
                         cwd=LAB, input=batch, text=True, capture_output=True, check=True)
    lines = run.stdout.splitlines()
    require(len(lines) == len(cases) == 618, len(lines))
    edges = {}
    for i, ((s, e), line) in enumerate(zip(cases, lines, strict=True), 1):
        a = json.loads(line)
        work, dst = prescribed(s, e)
        if work is None:
            answer = dict(decision="reject", reason="Unavailable")
        else:
            answer = dict(saved(dst), decision="commit",
                          requests=[{"port": "Work." + work, "fields": {}}])
        expected = dict(saved(dst), inputLine=i, status="ok", exitCode=0, stack=[],
                        wakeInMs=None, ageMs=0, answers=[answer], decision=answer["decision"],
                        requests=answer.get("requests", []))
        require(all(a[k] == v for k, v in expected.items()) and
                a.get("reason") == answer.get("reason"), (s, e, expected, a))
        edges[s, e] = (a["state"], a["fields"].get("left", 0)), a["decision"] == "commit"
    print(f"All {len(edges)} decisions agree on disposition, reason, work and successor.")
    return edges


def history(edges):
    # A product with one latched bit covers every finite history from fresh.
    start = FRESH, False
    seen = {start}
    pending = deque([start])
    while pending:
        s, prior = pending.popleft()
        for e in EVENTS:
            dst, commits = edges[s, e]
            pair = dst, prior or commits
            if pair not in seen:
                pending.append(pair)
                seen.add(pair)
    expected = {(s, s != FRESH) for s in RECORDS}
    require(seen == expected, seen ^ expected)
    print(f"Reached {len(seen)} record/commit-history pairs from fresh.")
    print("The record is fresh exactly when no earlier turn committed.")


def padding(edges):
    for s in RECORDS:
        dst, _ = edges[s, "InfoReply"]
        require((s in (MET, MISS)) == (dst in (MET, MISS)), (s, dst))
    print(f"InfoReply preserves open or closed status on all {len(RECORDS)} records.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    executable = parser.parse_args().cli.resolve()
    version = subprocess.check_output([executable, "--version"], text=True).strip()
    require(version == "Vowfox v0.2.0", version)
    print(version)
    decisions = compare(executable)
    history(decisions)
    padding(decisions)
