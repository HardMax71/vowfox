#!/usr/bin/env python3
"""Replay source, independent Lean proof and boundary decisions with v0.2.0."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = "correction.fox"


def require(condition, detail):
    if not condition:
        raise SystemExit(f"VAT check failed. {detail}")


def run(*args, source=None, env=None, ok=True):
    result = subprocess.run(args, cwd=ROOT, input=source, text=True, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if ok:
        require(result.returncode == 0, result.stdout)
    else:
        require(result.returncode != 0, f"Unexpected success {args}")
    return result.stdout


def batch(cli, requests):
    raw = "".join(json.dumps(item) + "\n" for item in requests)
    out = run(cli, "decide", "--batch", SOURCE, "--input", "-", source=raw)
    answers = [json.loads(line) for line in out.splitlines()]
    require(len(answers) == len(requests), "Wrong answer count")
    for pos, response in enumerate(answers, 1):
        require(response["status"] == "ok" and response["inputLine"] == pos, response)
    return answers


def expect(reply, name, reason=None, work=None):
    decision = "reject" if reason else "commit"
    expected = [] if work is None else [{"fields": {}, "port": "Action." + work}]
    require((reply["state"], reply["decision"], reply.get("reason"), reply["requests"])
            == (name, decision, reason, expected), reply)


def boundaries(cli):
    cases = set()
    for net in [0, 1, 9999, 10000, 10001, 12000, 49999, 50000, 50001, 6000000]:
        for box in [0, 1199999, 1200000, 5000000, 6000000, 100*net-1, 100*net, 100*net+1]:
            if 0 <= box <= 6000000:
                cases.update((net, box, deliberate) for deliberate in (False, True))
    cases = sorted(cases)
    submissions = [{"state": "fresh", "event": {"port": "Desk.Open",
                    "fields": {"net": e, "box": b, "deliberate": d}}} for e, b, d in cases]
    rows = batch(cli, submissions)
    attempts = batch(cli, [{"state": r["state"], "event": m}
                           for r in rows for m in ("Desk.M1", "Desk.M2")])
    retries = batch(cli, [{"state": r["state"], "event": "Desk.M2"} for r in attempts])
    counts = {"Choice": 0, "NoticeOnly": 0, "fresh": 0}
    for i, ((net, box, deliberate), opened) in enumerate(zip(cases, rows)):
        ordinary = not deliberate and net <= max(10000, min(50000, box//100))
        state = ("Choice" if ordinary else "NoticeOnly") if net else "fresh"
        counts[state] += 1
        expect(opened, state, None if net else "Empty")
        m1, m2 = attempts[2*i:2*i+2]
        after1, after2 = retries[2*i:2*i+2]
        if not net:
            for reply in [m1, m2, after1, after2]:
                expect(reply, "fresh", "Unavailable")
        else:
            expect(m2, "Selected", work="NotifySeparately")
            expect(after2, "Selected", "Unavailable")
            if ordinary:
                expect(m1, "Selected", work="AdjustReturn")
                expect(after1, "Selected", "Unavailable")
            else:
                expect(m1, "NoticeOnly", "SeparateRequired")
                expect(after1, "Selected", work="NotifySeparately")
    print(f"Checked {len(rows)} openings and {len(attempts) + len(retries)} attempts. {counts}")


def mutations(cli):
    original = (ROOT / SOURCE).read_text(encoding="utf-8")
    wrong = original.replace("net * 100 > box", "net * 100 >= box")
    require(wrong != original, "Comparator mutation not applied")
    # Keep examples out of both controls so only the agreement is at issue.
    rules = wrong.split("example ExactlyOnePercent")[0]
    failure = run(cli, "check", "--strict", "-", source=rules, ok=False)
    require("error[contract]" in failure, failure)
    shifted = rules.replace("event.net * 100 <= event.box", "event.net * 100 < event.box")
    require(shifted != rules, "Agreement mutation not applied")
    run(cli, "check", "--strict", "-", source=shifted)
    print("Moving the 1% boundary fails the original contract. Moving both passes local checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", default="vowfox", help="v0.2.0 proofs distribution executable")
    parser.add_argument("--lean", default="lean", help="Lean 4.37.1 executable")
    args = parser.parse_args()
    require(shutil.which(args.cli), "Missing Vowfox CLI")
    require(shutil.which(args.lean), "Missing Lean CLI")
    cli = str(Path(shutil.which(args.cli)).resolve())
    lean = os.path.abspath(shutil.which(args.lean))
    lib = Path(cli).parent / "runtime/lib/lean"
    require(lib.joinpath("Fox/ExtensionProof.olean").is_file(), "Missing companion proof runtime")
    require(run(cli, "--version").strip() == "Vowfox v0.2.0", "Need Vowfox v0.2.0")
    require("version 4.37.1," in run(lean, "--version"), "Need Lean 4.37.1")
    print(run(cli, "verify", "--strict", SOURCE, "VAT_Correction.lean"), end="")
    with tempfile.TemporaryDirectory(prefix="vat-check-") as directory:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, str(lib)]), LEAN_NUM_THREADS="3")
        env.pop("LEAN_SRC_PATH", None)
        for name in ("VAT_Correction", "VatStudy"):
            digest = Path(directory) / (name + ".olean")
            report = run(lean, "-s65536", "-DwarningAsError=true", "-R", ".", "-o",
                         str(digest), "./" + name + ".lean", env=env)
            require("sorryAx" not in report, report)
            if name == "VatStudy":
                require("VatStudy.result" in report, report)
                print(report, end="")
    boundaries(cli)
    mutations(cli)


if __name__ == "__main__":
    main()
