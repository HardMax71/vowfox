"""Compare the invoice program with the two approval bits of Chapters 1 and 2."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess

LAB = Path(__file__).resolve().parents[2] / "lab" / "invoice"
EVENTS = {"m": "Manager", "f": "Finance", "r": "Revise", "i": "Issue"}
OPEN = ("Ready", "ManagerOnly", "FinanceOnly", "Both")
RECORDS = (*OPEN, "Issued", "fresh")


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def prescribe(state, event):
    """Return a successor and requested work, or None for a refusal."""
    if state == "Issued":
        return None
    bits = 0 if state == "fresh" else OPEN.index(state)
    if event == "r":
        return "Ready", []
    if event == "i":
        if bits == 3:
            return "Issued", [dict(port="Ledger.Invoice", fields={})]
        return None
    signature = {"m": 1, "f": 2}[event]
    if bits & signature:
        return None
    return OPEN[bits | signature], []


def compare(cli):
    cases = list(product(RECORDS, EVENTS))
    data = "".join(json.dumps(dict(state=s, fields={}, ageMs=0, event="Desk." + EVENTS[e]))
                   + "\n" for s, e in cases)
    lines = subprocess.check_output(
        [cli, "decide", "approval.fox", "--batch", "--input", "-"],
        text=True, input=data, cwd=LAB).splitlines()
    require(len(lines) == len(cases) == 24, len(lines))
    table = {}
    for i, ((s, e), line) in enumerate(zip(cases, lines, strict=True), 1):
        actual = json.loads(line)
        expected = prescribe(s, e)
        if expected is None:
            target, work = s, []
            answer = dict(decision="reject", reason="Unavailable")
        else:
            target, work = expected
            answer = dict(decision="commit", state=target, fields={}, requests=work)
        fields = dict(state=target, fields={}, decision=answer["decision"], requests=work,
                      inputLine=i, status="ok", exitCode=0, stack=[], ageMs=0,
                      answers=[answer], wakeInMs=None)
        require(all(actual[k] == v for k, v in fields.items()) and
                actual.get("reason") == answer.get("reason"), (s, e, actual))
        table[s, e] = actual["state"], actual["decision"] == "commit"
    print("All 24 decisions agree on disposition, reason, work and successor.")
    return table


def check_observations(table):
    enabled = ["".join(e for e in EVENTS if table[s, e][1]) for s in RECORDS]
    require(enabled == ["mfr", "fr", "mr", "ri", "", "mfr"], enabled)
    print("The five ordinary records have distinct sets of committing requests.")
    actions = dict(m="approve", f="approve", r="revise", i="issue")
    menus = [{actions[e] for e in row} or {"closed"} for row in enabled]
    require(menus[:3] == [{"approve", "revise"}] * 3 and
            menus[3:] == [{"revise", "issue"}, {"closed"}, {"approve", "revise"}], menus)
    print("The display merges the two possible first signers.")
    for initial, result in (("Ready", False), ("ManagerOnly", True)):
        middle, first = table[initial, "f"]
        end, second = table[middle, "i"]
        require(first and second == result, (initial, middle, end))
        print(f"Finance then Issue from {initial} ends in {end}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    executable = parser.parse_args().cli.resolve()
    version = subprocess.check_output([executable, "--version"], text=True).strip()
    require(version == "Vowfox v0.2.0", version)
    print(version)
    check_observations(compare(executable))
