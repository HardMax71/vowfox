"""Compare the circulation example to a ledger and independently minimize future flags."""
import argparse
from collections import deque
import json
from pathlib import Path
import subprocess

CATALOGUE = Path(__file__).resolve().parents[1] / "catalogue"
REQUESTS = ("Register", "Borrow", "Return")
FRESH = ("fresh", 0)


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def ledger(record, event):
    stage, completed = record
    if stage == "fresh" and event == "Register":
        return ("Available", 0), "Listed"
    if stage == "Available" and event == "Borrow":
        return ("Out", completed), "Lent"
    if stage == "Out" and event == "Return":
        return ("Available", completed + 1), "Received"
    return record, None


def encode(record):
    stage, n = record
    return dict(state=stage, fields={} if stage == "fresh" else {"n": min(n, 2)})


def verify(cli):
    cases = [(r, e) for r in [FRESH, *((s, n) for s in ("Available", "Out")
                                      for n in range(10))] for e in REQUESTS]
    data = "".join(json.dumps(dict(**encode(r), ageMs=0, event="Desk." + e)) + "\n"
                   for r, e in cases)
    run = subprocess.run([cli, "decide", "loans.fox", "--batch", "--input", "-"],
                         cwd=CATALOGUE, input=data, text=True, capture_output=True, check=True)
    for i, ((r, e), line) in enumerate(zip(cases, run.stdout.splitlines(), strict=True), 1):
        a = json.loads(line)
        nxt, work = ledger(r, e)
        require(a["status"] == "ok" and a["inputLine"] == i and len(a["answers"]) == 1, a)
        require(a["decision"] == ("commit" if work else "reject"), a)
        require(a["requests"] == ([dict(port="Work." + work, fields={})] if work else []), a)
        require(a.get("reason") == (None if work else "Unavailable"), a)
        require(dict(state=a["state"], fields=a["fields"]) == encode(nxt), (r, e, a))
        require(not a["stack"] and a["wakeInMs"] is None, a)
    print("All 21 stored decisions and their successors agree with the ledger.")
    print("The 63 probes include uncapped ledger counts 0 through 9 and the unopened copy.")


def width(k):
    # The abstract state records whether the kth return has happened.
    # This is an exact finite quotient of the unbounded count for threshold k.
    queue = deque([FRESH])
    graph = {}
    while queue:
        r = queue.popleft()
        if r in graph:
            continue
        graph[r] = []
        for e in REQUESTS:
            (s, n), _ = ledger(r, e)
            t = (s, min(k, n))
            graph[r].append(t)
            queue.append(t)
    classes = {r: int(r[1] == k) for r in graph}
    while True:
        ranks, nxt = {}, {}
        for r, edges in graph.items():
            label = (classes[r], tuple(classes[t] for t in edges))
            nxt[r] = ranks.setdefault(label, len(ranks))
        if nxt == classes:
            break
        classes = nxt
    return max(len({v for r, v in classes.items() if r[0] == q})
               for q in ("fresh", "Available", "Out"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    cli = parser.parse_args().cli.resolve()
    require(subprocess.check_output([cli, "--version"], text=True).strip() == "Vowfox v0.2.0", cli)
    verify(cli)
    for threshold in range(1, 33):
        observed = width(threshold)
        require(observed == threshold + 1, (threshold, observed))
    print("The future flag partitions require k+1 field values per worst record for k=1..32.")
