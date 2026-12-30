"""Independent timer model, schedule bounds and optional Vowfox v0.2.0 checks."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TIMER = ROOT / "timer"
FRAMES = ("fresh", "Waiting0", "Waiting1", "Escalated", "Closed")
EVENTS = ("wake", "Desk.Open", "Desk.Flag", "Desk.Close")
DELAY = {"Waiting": 2, "Escalated": 4}
LIMIT = max(DELAY.values()) + 1


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def record(s):
    if s.startswith("Waiting"):
        return dict(state="Waiting", fields={"flag": int(s[-1])})
    return dict(state=s, fields={})


def evaluate(s, age, event):
    """The thresholds are first eligible ages (3 and 5), measured from entry."""
    answers, work = [], []

    def commit(dst, output=None):
        nonlocal s, age
        requests = [] if output is None else [dict(port="Work." + output, fields={})]
        work.extend(requests)
        if record(s)["state"] != record(dst)["state"]:
            age = 0
        s = dst
        answers.append(dict(decision="commit", requests=requests, **record(s)))

    # At most one expiry. A stage entered here starts at the observation time.
    if s.startswith("Waiting") and age >= 3:
        commit("Escalated", "Alert")
    elif s == "Escalated" and age >= 5:
        commit("Closed", "Archive")
    if event == "Desk.Open" and s in ("fresh", "Escalated"):
        commit("Waiting0")
    elif event == "Desk.Flag" and s.startswith("Waiting"):
        commit("Waiting1")
    elif event == "Desk.Close" and (s.startswith("Waiting") or s == "Escalated"):
        commit("Closed")
    elif event != "wake":
        answers.append(dict(decision="reject", reason="Unavailable"))
    tag = record(s)["state"]
    wait = DELAY[tag] + 1 - age if tag in DELAY else None
    reply = dict(**record(s), ageMs=age, wakeInMs=wait, answers=answers, requests=work,
                 decision=answers[-1]["decision"] if answers else "idle", stack=[])
    if reply["decision"] == "reject":
        reply["reason"] = "Unavailable"
    return s, reply


def projected(reply):
    return {**reply, "ageMs": min(reply["ageMs"], LIMIT)}


def abstract_cases():
    # Include every capped input cell and deliberately large out-of-class times.
    return list(product(FRAMES, (*range(LIMIT+1), LIMIT+1, 100, 10**12), EVENTS))


def clocks():
    for s, age, e in abstract_cases():
        _, exact = evaluate(s, age, e)
        _, capped = evaluate(s, min(LIMIT, age), e)
        check(projected(exact) == projected(capped), (s, age, e))
    # A same-tag update preserves entry. Returning to Waiting after two
    # changes in one turn, however, resets the clock.
    s, flag = evaluate("Waiting0", 2, "Desk.Flag")
    check(s == "Waiting1" and (flag["ageMs"], flag["wakeInMs"]) == (2, 1), flag)
    dst, reopen = evaluate(s, flag["ageMs"] + 1, "Desk.Open")
    check(dst == "Waiting0" and (reopen["ageMs"], reopen["wakeInMs"]) == (0, 3)
          and len(reopen["answers"]) == 2, reopen)
    dst, late = evaluate("Waiting0", 100, "Desk.Flag")
    check(dst == "Escalated" and late["decision"] == "reject" and
          late["requests"] == [{"port": "Work.Alert", "fields": {}}] and
          late["wakeInMs"] == 5, late)
    # Exact raw elapsed time is observable outside the quotient.
    a = evaluate("Closed", 6, "wake")[1]
    b = evaluate("Closed", 100, "wake")[1]
    check(a != b and projected(a) == projected(b), (a, b))
    print("Timer: 120 capped frame-age-input cells plus 60 large-age probes."
          " Same-stage update, late refusal and re-entry agree.")


def schedules():
    # All positive-gap prefixes up to the first crossing of d. Removing
    # finitely many zero intervals leaves the same first firing time.
    prefixes = 0
    for d, g in product(range(1, 10), range(1, 7)):
        hits = set()
        queue = [0]
        while queue:
            t = queue.pop()
            if t > d:
                hits.add(t)
                prefixes += 1
            else:
                queue.extend(t + dt for dt in range(1, g+1))
        check(hits == set(range(d+1, d+g+1)), (d, g, hits))
        for i in range(d+1):
            for j in range(i+1, d+2):
                delta = d + 1 - j
                check(i + delta <= d < j + delta, (i, j, delta))
    # Time divergence alone allows missing an arbitrarily distant bound:
    # first successful call at L+1 followed by unit increments forever.
    for deadline in (3, 10**6):
        out = evaluate("Waiting0", deadline+1, "wake")[1]
        check(out["requests"][0]["port"] == "Work.Alert", out)
    # Repeating this single turn keeps time advancing and sends an alert on
    # every iteration. Archive never fires, since Open returns to Waiting.
    s, out = evaluate("Waiting0", 3, "Desk.Open")
    check(s == "Waiting0" and out["ageMs"] == 0 and
          [w["port"] for w in out["requests"]] == ["Work.Alert"], out)
    print(f"Timer: {prefixes} first-crossing prefixes, all 54 (duration, gap) pairs "
          "attain exactly [d+1,d+g]. Repeated late Open prevents archiving.")


def bounded_reopens():
    # Explore every post-turn frame with exactly k remaining reopen credits.
    # This additional premise restricts successful reopens in the environment.
    total = 0
    for g in range(1, 7):
        def credit(s, age, k):
            if s == "Closed":
                return 0
            return k*(6+g) + (4+g if s == "Escalated" else 6+2*g) - age

        for k in range(6):
            for src in ("Waiting0", "Waiting1", "Escalated"):
                for age, dt, event in product(range(5 if src == "Escalated" else 3),
                                              range(g+1), EVENTS):
                    dst, out = evaluate(src, age+dt, event)
                    spent = int(event == "Desk.Open" and out["decision"] == "commit")
                    if spent > k:
                        continue
                    check(dt + credit(dst, out["ageMs"], k-spent) <= credit(src, age, k),
                          (src, age, dt, event, out))
                    total += 1
            # The last on-time Open consumes one credit each round. The
            # final cycle waits for both expirations at maximum spacing.
            wait = [(1, "wake")]*2 + [(g, "wake")]
            last = [(1, "wake")]*4
            cycle = wait + last[:-1] + [(1, "Desk.Open")]
            witness = cycle*k + wait + last + [(g, "wake")]
            state, age, elapsed, spent = "Waiting0", 0, 0, 0
            for dt, event in witness:
                check(state != "Closed", (state, elapsed))
                state, out = evaluate(state, age+dt, event)
                age = out["ageMs"]
                elapsed += dt
                spent += int(event == "Desk.Open" and out["decision"] == "commit")
            check(spent == k and state == "Closed" and elapsed == credit("Waiting0", 0, k),
                  (g, k, elapsed))
    print(f"Timer: {total} transitions checked. All 36 schedules attain k*(6+g)+6+2*g "
          "for g=1..6 and k=0..5.")


def release(path):
    resolved = shutil.which(path)
    if not resolved:
        raise SystemExit("Supply the v0.2.0 proofs distribution with --cli.")
    cli = str(Path(resolved).resolve())

    def run(*cmd, data=None, env=None):
        r = subprocess.run(cmd, input=data, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, cwd=TIMER, env=env)
        if r.returncode:
            raise RuntimeError(r.stdout)
        return r.stdout

    check(run(cli, "--version").strip() == "Vowfox v0.2.0", "release mismatch")
    check("version 4.37.1," in run("lean", "--version"), "Lean version mismatch")
    print(run(cli, "verify", "--strict", "escalation.fox", "Study_Escalation.lean"), end="")
    cases = abstract_cases()
    batch = "".join(json.dumps(dict(**record(s), ageMs=t, event=e)) + "\n"
                    for s, t, e in cases)
    outputs = run(cli, "decide", "escalation.fox", "--batch", "--input", "-", data=batch)
    lines = outputs.splitlines()
    check(len(lines) == len(cases) == 180, len(lines))
    for n, (case, line) in enumerate(zip(cases, lines), 1):
        output = json.loads(line)
        check(output["status"] == "ok" and output["inputLine"] == n, output)
        _, expected = evaluate(*case)
        check({k: output[k] for k in expected} == expected, (case, expected, output))
    print("Released timer agrees on all 180 probes, including ordered answers and exact ages.")
    runtime = Path(cli).parent / "runtime/lib/lean"
    with tempfile.TemporaryDirectory(prefix="timed-study-") as work:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((work, str(runtime))),
                   LEAN_NUM_THREADS="3")
        env.pop("LEAN_SRC_PATH", None)
        for name in ("Time", "RuntimeStudy", "Study_Escalation", "EscalationStudy", "PhaseStudy"):
            location = ROOT.parent / "proofs" if name == "Time" else TIMER
            report = run("lean", "-s65536", "-DwarningAsError=true", "-R", str(location),
                         "-o", str(Path(work)/(name + ".olean")), str(location/(name + ".lean")),
                         env=env)
            check("sorryAx" not in report, report)
            if name in ("RuntimeStudy", "EscalationStudy", "PhaseStudy"):
                print(report, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", help="Additionally check the actual v0.2.0 release and Lean proofs")
    args = parser.parse_args()
    clocks()
    schedules()
    bounded_reopens()
    if args.cli:
        release(args.cli)
