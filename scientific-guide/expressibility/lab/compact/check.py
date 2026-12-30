"""Compare the compact released program with the raw clock transition rules."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from clockcase import INITIAL, process
from realize import Answer, Table, verify


def check(ok, evidence):
    if not ok:
        raise AssertionError(evidence)


def main(cli):
    def run(*cmd, data=None):
        p = subprocess.run([cli, *cmd], input=data, capture_output=True, text=True, cwd=ROOT)
        if p.returncode:
            raise RuntimeError(p.stderr + p.stdout)
        return p.stdout

    check(run("--version").strip() == "Vowfox v0.2.0", "version mismatch")
    print(run("verify", "--strict", "clock.fox", "Study_CompactClock.lean"), end="")
    task = process()
    rows = [("fresh", 0), *task.edges]
    cells = [{} for _ in rows]
    cases = [(j, event) for j, state in enumerate(rows)
             for event in task.edges[state if j else INITIAL]]
    def fields(n):
        return {"left": n} if n else {}
    def serialize(j, event):
        phase, n = rows[j]
        return json.dumps(dict(state=phase, fields=fields(n), ageMs=0,
                               event="Input." + event.name))
    data = "".join(serialize(*case) + "\n" for case in cases)
    lines = run("decide", "clock.fox", "--batch", "--input", "-", data=data).splitlines()
    check(len(lines) == len(cases) == 618, len(lines))
    for count, ((j, event), line) in enumerate(zip(cases, lines), 1):
        a = json.loads(line)
        check(a["inputLine"] == count and a["status"] == "ok" and
              a["wakeInMs"] is None and not a["stack"] and len(a["answers"]) == 1, a)
        check(a["decision"] in {"commit", "reject"} and all(
            not w["fields"] and w["port"].startswith("Work.") for w in a["requests"]), a)
        out = Answer(a["decision"] == "commit",
                     tuple(w["port"][5:] for w in a["requests"]), a.get("reason", ""))
        check(out == event.at("Clock")[1], (rows[j], event, a))
        dst = event.dst if out.commit else rows[j]
        check((a["state"], a["fields"]) == (dst[0], fields(dst[1])), (rows[j], event, a))
        cells[j][event.name] = (out, rows.index(dst))
    table = Table({"Initial":0}, [""] * len(rows), cells)
    mismatch = verify(task, "Clock", table)
    check(mismatch is None, mismatch)
    print("Compact clock agrees on all 618 primitive decisions, including successors and work.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", default="vowfox")
    args = parser.parse_args()
    main(str(Path(args.cli).resolve()) if "/" in args.cli else args.cli)
