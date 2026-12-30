"""Check Chapter 7's timing examples and compute worst-case closure times.

The CLI experiment uses the supplied Vowfox source with durations 2 and 4.
The independent longest-path search varies both durations in a stage model.
"""
import argparse
from functools import cache
from itertools import product
import json
from pathlib import Path
import subprocess


LAB = Path(__file__).resolve().parents[2] / "expressibility" / "lab" / "timer"
FRESH, WAIT, FLAG, ESCALATED, CLOSED = range(5)
STAGES = ("fresh", "Waiting", "Waiting", "Escalated", "Closed")
EVENTS = ("wake", "Desk.Open", "Desk.Flag", "Desk.Close")
AGES = (*range(6), 6, 100, 10**12)
EXPIRY = {WAIT: (3, ESCALATED, "Work.Alert"),
          FLAG: (3, ESCALATED, "Work.Alert"),
          ESCALATED: (5, CLOSED, "Work.Archive")}
TRANSITIONS = {
    "Desk.Open": {FRESH: WAIT, ESCALATED: WAIT},
    "Desk.Flag": {WAIT: FLAG, FLAG: FLAG},
    "Desk.Close": {WAIT: CLOSED, FLAG: CLOSED, ESCALATED: CLOSED},
}


def require(ok, evidence):
    if not ok:
        raise AssertionError(evidence)


def record(q):
    return dict(state=STAGES[q], fields={"flag": int(q == FLAG)} if q in (WAIT, FLAG) else {})


def expected(q, age, event):
    answers, work = [], []
    if q in EXPIRY and age >= EXPIRY[q][0]:
        _, q, port = EXPIRY[q]
        age = 0
        work = [dict(port=port, fields={})]
        answers.append(dict(record(q), decision="commit", requests=work))
    if event != "wake":
        dst = TRANSITIONS[event].get(q)
        if dst is None:
            answers.append(dict(decision="reject", reason="Unavailable"))
        else:
            if STAGES[dst] != STAGES[q]:
                age = 0
            q = dst
            answers.append(dict(record(q), decision="commit", requests=[]))
    delay = EXPIRY[q][0] - age if q in EXPIRY else None
    last = answers[-1] if answers else {"decision": "idle"}
    return dict(record(q), ageMs=age, wakeInMs=delay, stack=[], answers=answers,
                requests=work, decision=last["decision"], reason=last.get("reason"))


def compare(cli):
    cases = list(product(range(len(STAGES)), AGES, EVENTS))
    batch = "".join(json.dumps(dict(record(q), ageMs=a, event=e)) + "\n"
                    for q, a, e in cases)
    run = subprocess.run([cli, "decide", "escalation.fox", "--batch", "--input", "-"],
                         cwd=LAB, input=batch, text=True, capture_output=True, check=True)
    lines = run.stdout.splitlines()
    require(len(lines) == len(cases) == 180, len(lines))
    for i, (case, line) in enumerate(zip(cases, lines, strict=True), 1):
        actual = json.loads(line)
        actual.setdefault("reason", None)
        target = dict(expected(*case), inputLine=i, status="ok", exitCode=0)
        require(all(actual[k] == value for k, value in target.items()), (case, target, actual))
    print("All 180 CLI probes agree on ordered answers, work, final record, age and wake delay.")


def longest(u, v, g, k):
    """Maximize elapsed time to first closure, starting just after opening."""
    @cache
    def visit(waiting, age, credits):
        times = []
        for gap in range(g + 1):
            elapsed = age + gap
            # A close request always closes by the end of this turn.
            times.append(gap)
            if not waiting and elapsed > v:
                continue  # The archival timer fires before any reopen.
            still_waiting = waiting and elapsed <= u
            next_age = 0 if waiting and not still_waiting else elapsed
            # A wake also covers any flag or refusal with the same timing
            # effect. Zero-gap self-loops can be deleted without changing cost.
            if gap:
                times.append(gap + visit(still_waiting, next_age, credits))
            if not still_waiting and credits:
                # This includes a reopen on the very turn that issued the alert.
                times.append(gap + visit(True, 0, credits - 1))
        return max(times)

    cost = visit(True, 0, k)
    visit.cache_clear()
    return cost


def timed_trace(cli):
    """Feed each actual returned record and its age into the next call."""
    saved, age = record(FRESH), 0
    work = []
    for now in range(0, 19, 2):
        event = "Desk.Open" if now in (0, 8) else "wake"
        data = json.dumps(dict(saved, ageMs=age + (2 if now else 0), event=event)) + "\n"
        raw = subprocess.run([cli, "decide", "escalation.fox", "--batch", "--input", "-"],
                             cwd=LAB, input=data, text=True, capture_output=True, check=True)
        a = json.loads(raw.stdout)
        require(a["status"] == "ok" and not a["stack"], a)
        saved = dict(state=a["state"], fields=a["fields"])
        age = a["ageMs"]
        work.extend((now, w["port"]) for w in a["requests"])
        require((now == 18) == (saved["state"] == "Closed"), a)
        expected_stage = WAIT if now in (0, 2, 8, 10) else CLOSED if now == 18 else ESCALATED
        require(saved == record(expected_stage), (now, saved))
        require(age == (0, 2, 0, 2, 0, 2, 0, 2, 4, 0)[now // 2], (now, age))
    require(work == [(4, "Work.Alert"), (12, "Work.Alert"), (18, "Work.Archive")], work)
    print("Two-millisecond gaps and one reopen at 8 ms give alerts at 4 and 12 ms and closure at 18 ms.")


def schedules():
    count = 0
    for u, v, g, k in product(range(1, 8), range(1, 8), range(1, 8), range(5)):
        observed = longest(u, v, g, k)
        bound = k * (u + g + v) + u + v + 2 * g
        require(observed == bound, (u, v, g, k, observed, bound))
        count += 1
    print(f"Longest paths attain the closure bound for all {count} stage-model settings.")
    print("Waiting duration, escalation duration and maximum gap each range from 1 to 7.")
    print("The limit on successful reopens ranges from 0 to 4.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    executable = parser.parse_args().cli.resolve()
    version = subprocess.check_output([executable, "--version"], text=True).strip()
    require(version == "Vowfox v0.2.0", version)
    print(version)
    compare(executable)
    timed_trace(executable)
    schedules()
