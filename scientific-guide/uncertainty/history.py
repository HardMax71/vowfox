"""Measure full replay and checkpoint resumption in the same warmed evaluator."""
import json
from pathlib import Path
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

cli = ".lake/build/bin/vowfox"
scope = dict(caseId="J", edition="1")


def event(index, key=None):
    if index == 0:
        request = dict(port="Desk.Start", fields=dict(job="J", total=1000))
    else:
        request = dict(port="Press.Count", fields=dict(job="J", left=1000-index))
    return dict(id=key or f"r{index}", revision=index, event=request)


def wire(row):
    return json.dumps(row, separators=(",", ":"), sort_keys=True).encode()


def evaluate(worker, request):
    line = wire(request) + b"\n"
    start = perf_counter_ns()
    worker.stdin.write(line)
    worker.stdin.flush()
    reply = worker.stdout.readline()
    ms = (perf_counter_ns() - start) / 1e6
    value = json.loads(reply)
    assert "error" not in value, value
    return value, ms


def measure(worker, full, compact, row, kind):
    history = full["history"]
    n = len(history)
    elapsed = [[], []]
    sizes = [len(wire(full)), len(wire(compact))]
    for i in range(5):
        results = [None, None]
        for j in (i % 2, 1 - i % 2):
            results[j], ms = evaluate(worker, [full, compact][j])
            elapsed[j].append(ms)
        a, b = results
        assert a["decision"] == "commit"
        if kind == "journal":
            assert a["revision"] == n+1 and a["fields"]["left"] == 1000-n
        else:
            assert a["records"]["Plan"]["fields"]["used"] == 2
        size = sizes + [len(wire(a)), len(wire(b))]
        assert a.pop("history") == history + [row]
        assert b.pop("checkpoint")["format"] == f"vowfox.{kind}/1"
        assert a == b
    if n >= 512:
        assert size[1] < size[0] and size[3] < size[2]
    print(f"{n}: request {size[0]} / {size[1]} B, reply {size[2]} / {size[3]} B, "
          f"median {median(elapsed[0]):.3f} / {median(elapsed[1]):.3f} ms", flush=True)


def journal(worker, n):
    history = [event(i) for i in range(n)]
    # One verified import through the previous turn. Exclude it from both timings.
    seed, _ = evaluate(worker, dict(scope=scope, history=history[:-1], **history[-1]))
    assert seed["revision"] == n
    full = dict(history=history, **event(n))
    compact = dict(scope=scope, checkpoint=seed["checkpoint"], **event(n))
    measure(worker, full, compact, event(n), "journal")


def linked(worker):
    # The same concrete population recurs after each reserve/undo pair.
    owner = dict(populationId="P", edition="1")
    start = dict(case=1, afterMs=0, event=dict(port="Plan.Owner.Open", fields=dict(limit=4)))
    reserve = dict(case=1, afterMs=0, event=dict(port="Plan.Owner.Reserve", fields=dict(units=2)))
    undo = dict(case=1, afterMs=0, event="Plan.undo")
    first = None
    for pairs in [0, 8, 32, 128, 256, 2048]:
        history = [start] + [reserve, undo] * pairs
        seed, _ = evaluate(worker, dict(cases=1, scope=owner, history=history[:-1], **history[-1]))
        token = seed["checkpoint"]
        if first is None:
            first = token
        assert token == first
        full = dict(cases=1, history=history, **reserve)
        compact = dict(cases=1, scope=owner, checkpoint=token, **reserve)
        measure(worker, full, compact, reserve, "flow")


def rights(worker):
    replies = []
    for key in ("first", "other"):
        seed, _ = evaluate(worker, dict(scope=scope, history=[event(0)], **event(1, key)))
        change = dict(port="correct", fields=dict(actor="Press", receipt="first", amount=2))
        reply, _ = evaluate(worker, dict(scope=scope, checkpoint=seed["checkpoint"],
                                         id="edit", revision=2, event=change))
        replies.append(reply)
    good, missing = replies
    assert good["decision"] == "commit" and missing["reason"] == "UnknownReceipt"
    print("Equal counts, jobs and revisions, different receipt IDs:", good["decision"], missing["reason"])


def run():
    with tempfile.TemporaryDirectory() as directory:
        bundle = Path(directory) / "policy.turn"
        bundle.write_bytes(subprocess.check_output([cli, "pack", "docs/examples/printing.fox"], timeout=60))
        with subprocess.Popen([cli, "run", bundle], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as worker:
            rights(worker)
            print("Full replay / checkpoint, one additional commit")
            for n in [1, 16, 64, 256, 512]:
                journal(worker, n)
            worker.stdin.close()
            assert worker.wait(timeout=10) == 0
        bundle.write_bytes(subprocess.check_output([cli, "pack", "docs/examples/reservations.fox"], timeout=60))
        with subprocess.Popen([cli, "run", bundle], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as worker:
            print("Full replay / checkpoint, one additional reservation")
            linked(worker)
            worker.stdin.close()
            assert worker.wait(timeout=10) == 0


if __name__ == "__main__":
    run()
