"""Independent finite controls for a filing and for repeated reviews.

Compare complete packed responses, transforming only stored state names
and fields. This script never participates in the migration decision.
"""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def invoke(cli, *args, data=""):
    p = subprocess.run([cli, *args], input=data, text=True, capture_output=True, timeout=180)
    if p.returncode:
        raise RuntimeError(f"{args} failed. {p.stderr[:500]} {p.stdout[:500]}")
    return p.stdout


def responses(cli, plan, rows):
    data = "".join(json.dumps(row) + "\n" for row in rows)
    replies = invoke(cli, "run", plan, data=data).splitlines()
    assert len(replies) == len(rows)
    return list(map(json.loads, replies))


def move(record):
    mapped = record.copy()
    if record.get("state") == "Waiting":
        fields = record["fields"]
        assert set(fields) == {"round", "left"}
        mapped["state"] = {1: "Initial", 2: "Appeal", 3: "Round3"}[fields["round"]]
        mapped["fields"] = {"left": fields["left"]}
    for key in ("stack", "answers"):
        if key in record:
            mapped[key] = [move(r) for r in record[key]]
    return mapped


def wake(reply):
    assert reply["wakeInMs"] == 300001 and reply["ageMs"] == 0
    return dict(state=reply["state"], fields=reply["fields"], stack=reply["stack"],
                ageMs=reply["wakeInMs"], event="wake")


def prepare(cli, folder, prefix, mapping):
    sources = [HERE / f"{prefix}-{i}.fox" for i in (1, 2)]
    review = json.loads(invoke(cli, "migrate", "--review", HERE / "filing.json",
                               "--map", HERE / mapping, *sources, "--json"))
    assert review["status"] == "eligible"
    assert all(c["method"] == "symbolic branches" for c in review["checks"])
    plans = []
    for src in sources:
        plan = folder / src.with_suffix(".turn").name
        plan.write_text(invoke(cli, "pack", src))
        plans.append(plan)
    return plans


def cycles(cli, folder):
    plans = prepare(cli, folder, "cycle", "cycle-map.fox")
    cases = list(product((1, 2, 3), (1, 2, 3), (300000, 300001)))

    def file(r):
        return dict(port="Office.File", fields=dict(round=r, amount=23))

    requests = [dict(state="fresh", fields={}, stack=[], ageMs=0, event=file(r))
                for r, _, _ in cases]
    runs = []
    for p in plans:
        starts = responses(cli, p, requests)
        refile = [dict(state=s["state"], fields=s["fields"], stack=s["stack"],
                       ageMs=age, event=file(t))
                  for s, (_, t, age) in zip(starts, cases, strict=True)]
        finals = responses(cli, p, refile)
        runs.append((starts, finals))
    for old, new in zip(*runs, strict=True):
        assert list(map(move, old)) == new
    for (r, t, age), reply in zip(cases, runs[0][1], strict=True):
        if age == 300000:
            assert reply["decision"] == "reject" and reply["wakeInMs"] == 1
            assert reply["fields"]["round"] == r and not reply["requests"]
        else:
            assert [a["state"] for a in reply["answers"]] == ["Done", "Waiting"]
            assert reply["requests"] == [{"port": "Clerk.Escalate", "fields": {"round": r}}]
            assert reply["fields"]["round"] == t and reply["wakeInMs"] == 300001
    return {"refilings": len(cases), "packedReplies": 4 * len(cases), "differences": 0}


def compare(cli, folder):
    plans = prepare(cli, folder, "filing", "split.fox")
    cases = list(product((1, 2), range(10001)))
    for start in range(0, len(cases), 2000):
        group = cases[start:start+2000]
        requests = [dict(state="fresh", fields={}, stack=[], ageMs=0,
                         event=dict(port="Office.File", fields=dict(round=r, amount=v)))
                    for r, v in group]
        old, new = (responses(cli, p, requests) for p in plans)
        for (r, v), a, b in zip(group, old, new, strict=True):
            assert a["fields"] == {"round": r, "left": v} and a["decision"] == "commit"
            assert move(a) == b, (r, v)
        expired = [responses(cli, p, list(map(wake, replies)))
                   for p, replies in zip(plans, (old, new), strict=True)]
        for (r, v), a, b in zip(group, *expired, strict=True):
            assert a["requests"] == [{"port": "Clerk.Escalate", "fields": {"round": r}}]
            assert a["state"] == "Done" and move(a) == b, (r, v)
    return {"filings": len(cases), "expiries": len(cases), "packedReplies": 4 * len(cases),
            "differences": 0}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        result = compare(sys.argv[1], Path(work))
        result["cycles"] = cycles(sys.argv[1], Path(work))
        print(json.dumps(result, indent=2))
