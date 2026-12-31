"""Check the monitor, circulation program and generic proofs with the v0.2.0 proofs release."""
import argparse
from collections import defaultdict
from functools import cache
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_audit import audit

ROOT = Path(__file__).resolve().parent
LAB = ROOT.parent / "expressibility" / "lab" / "compact"
EVENTS = ("Day", "Determine", "Info", "Fee", "InfoReply", "FeeReply")
WORD = ("FeeReply", "Info", "InfoReply") + ("Day",) * 19
STATES = [(p, r) for p in "ABIFG" for r in range(1, 21)] + [("Met", 0), ("Miss", 0)]
FRESH = ("fresh", 0)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(*cmd, cwd=LAB, data=None, env=None):
    task = subprocess.run(cmd, input=data, capture_output=True, text=True, cwd=cwd, env=env)
    if task.returncode:
        raise RuntimeError(task.stdout + task.stderr)
    return task.stdout


def table(cli):
    rows = [(s, e) for s in [FRESH, *STATES] for e in EVENTS]
    batch = "".join(json.dumps(dict(state=p, fields={"left": n} if n else {},
                                    ageMs=0, event="Input." + e)) + "\n"
                    for (p, n), e in rows)
    replies = run(cli, "decide", "clock.fox", "--batch", "--input", "-", data=batch)
    cells = {}
    for i, (key, line) in enumerate(zip(rows, replies.splitlines(), strict=True), 1):
        a = json.loads(line)
        require(a["inputLine"] == i and a["status"] == "ok" and len(a["answers"]) == 1
                and a["wakeInMs"] is None and not a["stack"], a)
        require(all(not w["fields"] for w in a["requests"]), a)
        work = tuple(w["port"] for w in a["requests"])
        if a["decision"] == "commit":
            require(len(work) == 1 and work[0].startswith("Work."), a)
            obs = work[0][5:]
        else:
            require(a["decision"] == "reject" and not work and a["reason"] == "Unavailable", a)
            obs = "-"
        dst = a["state"], a["fields"].get("left", 0)
        require(dst in STATES or dst == FRESH, a)
        require(a["fields"] == ({"left": dst[1]} if dst[1] else {}), a)
        cells[key] = obs, dst
    print(f"Read {len(cells)} single-step decisions from the CLI.")
    return cells


def analyse(cells):
    def trace(s):
        replies = []
        for e in WORD:
            obs, s = cells[s, e]
            replies.append(obs)
        return tuple(replies)

    starts = {("-","Accepted","Accepted"): "A", ("-","-","-"): "B",
              ("-","-","Accepted"): "I", ("Accepted",)*3: "F",
              ("Accepted","-","-"): "G"}
    traces = {s: trace(s) for s in STATES}
    for (p, r), seq in traces.items():
        if r:
            require(starts[seq[:3]] == p, (p, seq))
            suffix = ("Tick",) * (r - 1)
            if r < 20:
                suffix += ("Exhausted",) + ("Miss",) * (19 - r)
            require(seq[3:] == suffix, (r, seq))
        else:
            require(seq == (p,) * len(WORD), seq)
    require(len(set(traces.values())) == 102 and trace(FRESH) == traces["A", 20], traces)
    print("Fixed word of length 22 recovered 102 states. Fresh matched A(20).")

    # Equivalence after all words of length <= d, via successive partition refinement.
    groups = dict.fromkeys([FRESH, *STATES], 0)
    depth = 0
    while True:
        ranks = {}
        new = {}
        for s in groups:
            key = tuple((obs, groups[succ]) for obs, succ in (cells[s, e] for e in EVENTS))
            new[s] = ranks.setdefault(key, len(ranks))
        if new == groups:
            break
        groups = new
        depth += 1
    require(depth == 20 and len(set(groups.values())) == 102
            and groups[FRESH] == groups["A", 20], groups)
    print("Pairwise separation depth 20. The only equivalent records are fresh and A(20).")

    # Search all first requests. If two possible cases give the same answer and
    # successor, no continuation can recover which of the two started the run.
    @cache
    def possible(states, remaining):
        if len(states) <= 1:
            return True
        if remaining == 0:
            return False
        for e in EVENTS:
            branches = defaultdict(set)
            for s in states:
                o, q = cells[s, e]
                if q in branches[o]:
                    break
                branches[o].add(q)
            else:
                if all(possible(frozenset(bs), remaining - 1) for bs in branches.values()):
                    return True
        return False

    hard = frozenset({("F", 1), ("G", 1), ("F", 19), ("F", 20)})
    require(not possible(hard, 21) and possible(hard, 22), "adaptive depth")
    print("Adaptive search on F(1), G(1), F(19), F(20) failed at 21 and succeeded at 22.")


def proofs(runtime):
    version = run("lean", "--version").strip()
    require(version.startswith("Lean (version 4.37.1,"), version)
    print(version)
    with TemporaryDirectory() as work:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([work, str(runtime)]))
        dependencies = ("ClockModel", "Study_CompactClock", "ClockStudy")
        chapters = ("Refinement", "ClockRefinement", "Identification",
                    "OpenCase", "Released", "Migration", "History",
                    "ActiveMigration", "Retention", "PauseBudget",
                    "Joint", "FixedEncoder", "FourDeadlines", "FiveDeadlines")
        loans = ("Study_Loans", "LoanStudy")
        for src in dependencies + chapters + loans:
            cwd = LAB if src in dependencies else ROOT / "catalogue" if src in loans else ROOT
            if src == "Joint":
                cwd = ROOT.parent / "uncertainty"
            print(f"Checking {src}.lean", flush=True)
            out = run("lean", "-s65536", "-DwarningAsError=true", "-R", ".",
                      "-o", str(Path(work) / (src + ".olean")), "./" + src + ".lean",
                      cwd=cwd, env=env)
            audit(out, src)
            print(out, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", required=True, type=Path, help="path to the proofs distribution's vowfox")
    parser.add_argument("--experiment-only", action="store_true", help="skip the Lean replay")
    args = parser.parse_args()
    cli = args.cli.resolve()
    release = run(cli, "--version").strip()
    require(release == "Vowfox v0.2.0", release)
    print(release)
    print(run(cli, "verify", "--strict", "clock.fox", "Study_CompactClock.lean"), end="")
    print(run(cli, "verify", "--strict", "loans.fox", "Study_Loans.lean", cwd=ROOT / "catalogue"), end="")
    analyse(table(cli))
    if not args.experiment_only:
        proofs(cli.parent / "runtime" / "lib" / "lean")
    else:
        print("Skipped Lean replay (--experiment-only).")
