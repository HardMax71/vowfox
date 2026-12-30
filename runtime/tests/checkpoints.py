"""Compare complete journal replies across checked source, replay and restart."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = sys.argv[1]
printing = Path("docs/examples/printing.fox")
scope = dict(caseId="job-A", edition="2026.1")


def call(*args, rows=(), code=0):
    p = subprocess.run([cli, *args], input="".join(json.dumps(r) + "\n" for r in rows),
                       capture_output=True, timeout=120, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout[:500], p.stderr[:500])
    return p.stdout


def run(plan, *rows, code=0):
    replies = list(map(json.loads, call("run", plan, rows=rows, code=code).splitlines()))
    assert len(rows) == len(replies)
    return replies


def post(uid, revision, port, **fields):
    return dict(id=uid, revision=revision, event=dict(port=port, fields=fields))


start = post("open", 0, "Desk.Start", job="J", total=12)
count = post("r", 1, "Press.Count", job="J", left=8)
amend = post("a", 2, "amend", actor="Desk", amount=15)
edit = post("fix", 3, "correct", actor="Press", receipt="r", amount=2)
void = post("void", 5, "reverse", actor="Press", receipt="r")
finish = post("done", 6, "Press.Complete", job="J", left=15)


def compare(plan, cases):
    history, saved = [], dict(history=[])
    requests, replies = [], []
    for row, expected in cases:
        full = dict(history=history, **row)
        resume = dict(scope=scope, **saved, **row)
        # Compare cold starts, including an independently verified history import at every cut.
        plain, actual, imported = run(plan, full, resume, dict(full, scope=scope))
        assert imported == actual, (row, imported, actual)
        requests.append(resume)
        replies.append(actual.copy())
        history = plain.pop("history")
        cp = actual.pop("checkpoint")
        assert actual == plain, (row, actual, plain)
        assert actual.get("reason", actual["decision"]) == expected, (actual, expected)
        if expected != "commit" and "checkpoint" in saved:
            assert cp == saved["checkpoint"]
        assert actual["revision"] == len(history)
        saved = dict(checkpoint=cp)
    return requests, replies


def sequence(plan):
    cases = [
        (count, "StaleRevision"),
        (dict(count, revision=0), "OutOfOrder"),
        (start, "commit"),
        (post("r", 1, "Press.Count", job="other", left=8), "WrongJob"),
        (count, "commit"),
        (post("a", 2, "amend", actor="Press", amount=15), "Unauthorized"),
        (post("a", 2, "amend", actor="Desk", amount=4), "InvalidBalance"),
        (amend, "commit"),
        (edit, "commit"),
        (post("fix2", 4, "correct", actor="Press", receipt="r", amount=5), "commit"),
        (edit, "Duplicate"),
        (post("fix", 3, "correct", actor="Desk", receipt="r", amount=2), "ConflictingId"),
        (void, "commit"),
        (count, "Duplicate"),
        (dict(count, revision=6), "ConflictingId"),
        (post("r", 1, "Press.Count", job="J", left=7), "ConflictingId"),
        (post("fix3", 6, "correct", actor="Press", receipt="r", amount=4), "ReversedReceipt"),
        (post("x", 6, "reverse", actor="Press", receipt="r"), "ReversedReceipt"),
        (post("x", 6, "reverse", actor="Press", receipt="missing"), "UnknownReceipt"),
        (finish, "commit"),
        (void, "Duplicate"),
        (post("x", 7, "amend", actor="Desk", amount=14), "NotPending"),
    ]
    requests, replies = compare(plan, cases)
    batch = call("decide", printing, "--batch", "--input", "-", rows=requests)
    for i, (line, reply) in enumerate(zip(batch.splitlines(), replies, strict=True), 1):
        assert json.loads(line) == dict(reply, command="decide", diagnostics=[], exitCode=0,
                                        file=str(printing), inputLine=i, status="ok")
    print(f"{len(cases)} complete replies agree after restart, replay, import and checked source evaluation")
    return replies[2]["checkpoint"]


def equal_balances(plan):
    # The lower bound construction in scientific-guide/uncertainty/assessment.md.
    def change(i, amount):
        return post(f"a{i}", i, "amend", actor="Desk", amount=amount)

    histories = []
    for choices in product((15, 16), repeat=5):
        history = [start]
        for amount in choices:
            history += [change(len(history), amount), change(len(history)+1, 12)]
        histories.append(history)
    replies = run(plan, *(dict(scope=scope, history=h[:-1], **h[-1]) for h in histories))
    tokens = [r.pop("checkpoint") for r in replies]
    assert all(r == replies[0] for r in replies)
    assert replies[0]["revision"] == 11 and replies[0]["credits"] == []
    probes = []
    for h, token in zip(histories, tokens, strict=True):
        for i in range(1, len(h), 2):
            row = change(i, 15)
            probes.append((dict(history=h, **row), dict(scope=scope, checkpoint=token, **row)))
    replayed = run(plan, *(p[0] for p in probes))
    resumed = run(plan, *(p[1] for p in probes))
    for (full, saved), a, b in zip(probes, replayed, resumed, strict=True):
        assert a.pop("history") == full["history"] and b.pop("checkpoint") == saved["checkpoint"]
        assert a == b
        retry = full["history"][full["revision"]]["event"] == full["event"]
        assert a["reason"] == ("Duplicate" if retry else "ConflictingId")
    print(f"{len(probes)} retries distinguish {len(histories)} histories with equal apparent balances")


def invalid(plan, cp, tmp):
    valid = dict(scope=scope, checkpoint=cp, **count)
    bad = [dict(checkpoint=cp, **count), dict(valid, history=[]), dict(scope=scope, **count),
           dict(valid, state="Printing"), dict(scope=scope, history=[start, start], **count),
           dict(scope=scope, history=[{}], **count), dict(valid, event="no.such.port")]
    for s in [None, {}, dict(scope, caseId="other"), dict(scope, edition="2"),
              dict(scope, caseId=" "), dict(scope, edition=""), dict(scope, extra=0)]:
        bad.append(dict(valid, scope=s))
    for c in [None, {}, dict(cp, extra=0), dict(cp, format="later"), dict(cp, data=cp["data"]+" "),
              dict(cp, check="0"), dict(cp, edition="2"), dict(cp, caseId="J"), dict(cp, source="0")]:
        bad.append(dict(valid, checkpoint=c))
    *errors, good = run(plan, *bad, valid, code=1)
    assert all(set(r) == {"error"} for r in errors) and good["revision"] == 2, errors
    # Neither a different source nor an edited dependency can inherit the token.
    alt = tmp / "other.fox"
    alt.write_text(printing.read_text()+"\n")
    other = tmp / "other.turn"
    other.write_text(call("pack", alt))
    assert "source" in run(other, valid, code=1)[0]["error"]
    for row in [valid, dict(history=[], scope=scope, **start)]:
        out = call("ask", "--json", "--input", "-", printing, alt, rows=[dict(request=row)], code=1)
        assert "without scope or checkpoint" in out, out
    for name in ["deadline.fox", "recount.fox"]:
        other.write_text(call("pack", printing.parent / name))
        assert "error" in run(other, valid, code=1)[0]
    print("Malformed history, ambiguous requests, changed ownership and misuse rejected")


def with_work(tmp):
    # A real checked journal with an imported key, exact decimals, enum and effects.
    src = printing.read_text().split("history Recount")[0]
    src = src.replace("key Job", "import Print.Types { Job }\ntype Cost = decimal[0.01..999.99]\n"
                      "type Tier = Normal | Rush")
    src = src.replace("total: Copies)", "total: Copies, price: Cost, tier: Tier)", 1)
    src = src.replace("process Print", "sink Queue = Open(job: Job) | Counted(job: Job, left: Copies) "
                      "| Notify(job: Job)\n\nprocess Print")
    src = src.replace("Start(job, total) -> Printing(total, left = total)",
                      "Start(job, total, price, tier) -> Printing(total, left = total) emit Queue.Open(job)")
    src = src.replace("requests exactly []", "requests exactly [Queue.Open(job = event.job)]", 1)
    src = src.replace("-> Printing(total, left = event.left)",
                      "-> Printing(total, left = event.left) emit Queue.Counted(job, left = event.left) "
                      "emit Queue.Notify(job)")
    src = src.replace("requests exactly []", "requests exactly [Queue.Counted(job = state.job, "
                      "left = event.left), Queue.Notify(job = state.job)]", 1)
    (tmp / "types.fox").write_text("library Print.Types\nkey Job\n")
    (tmp / "print.fox").write_text(src)
    plan = tmp / "queue.turn"
    plan.write_text(call("pack", tmp / "print.fox"))
    opening = post("open", 0, "Desk.Start", job="J", total=12, price="42.00", tier="Rush")
    changed = post("open", 0, "Desk.Start", job="J", total=12, price="42.01", tier="Rush")
    requests, replies = compare(plan, [(opening, "commit"), (count, "commit"), (amend, "commit"),
                                        (opening, "Duplicate"), (changed, "ConflictingId")])
    assert [r["requests"] for r in replies] == [
        [dict(port="Queue.Open", fields=dict(job="J"))],
        [dict(port="Queue.Counted", fields=dict(job="J", left=8)),
         dict(port="Queue.Notify", fields=dict(job="J"))], [], [], []]
    (tmp / "types.fox").write_text("library Print.Types\nkey Job\n\n")
    plan.write_text(call("pack", tmp / "print.fox"))
    assert "dependencies" in run(plan, requests[1], code=1)[0]["error"]
    print("Decimal identity, external work and imported policy binding passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        plan = tmp / "printing.turn"
        plan.write_text(call("pack", printing))
        invalid(plan, sequence(plan), tmp)
        equal_balances(plan)
        with_work(tmp)
