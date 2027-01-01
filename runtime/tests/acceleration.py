"""Replay counted migration witnesses across guards, expiry and reversible work."""
from copy import deepcopy
from pathlib import Path
import tempfile

from checkpoints import run
from journals import pack
from live_layout import mapped
from preimages import guide, replay, scaled
from review import case, population

folder = guide / "instalments"
change = folder / "split.fox"
before = (folder / "filing-1.fox").read_text()
manual = (folder / "manual.fox").read_text().replace("7777", "7773")


def saved(payments, age=300000):
    return case("A", "Waiting", age, round=1, left=7773 + payments)


def write(tmp, old, new):
    a, b = tmp / "old.fox", tmp / "new.fox"
    a.write_text(old)
    b.write_text(new)
    return a, b


def witness(a, b, data, repeats):
    held = mapped(a, change, b, data, 1)
    assert held["rootCaseId"] == "A"
    s = held["search"]
    assert s["repeatedSteps"] == repeats and not s["solverFailed"]
    assert 0 < s["loopQueries"] <= s["queries"] <= s["maxQueries"] == 512
    assert s["maxReversibleRun"] == 64 and s["maxExpandedSteps"] == 512
    steps = held["witness"]["steps"]
    assert len(steps) == s["expandedSteps"]
    assert all(x["difference"] == "none" for x in steps[:-1])
    assert steps[-1]["difference"] == "mapped turn"
    return steps


def lengths(tmp):
    a, b = write(tmp, scaled(before), scaled(manual))
    for k in (350, 511):
        data = population([saved(k), case("B", "Done")])
        steps = witness(a, b, data, k)
        assert len(steps) == k + 1 and steps[-1]["afterReply"]["reason"] == "Manual"
        # Construct the entire input stream independently of the reported states.
        for side, plan, tag in (("before", pack(a), "Waiting"), ("after", pack(b), "Initial")):
            requests = []
            for i in range(k + 1):
                fields = dict(left=7773 + k - i)
                if side == "before":
                    fields["round"] = 1
                event = dict(port="Office.Accept" if i == k else "Office.Pay", fields={})
                requests.append(dict(state=tag, fields=fields, event=event, ageMs=300000, stack=[]))
            assert requests == [x[side + "Request"] for x in steps]
            assert run(plan, *requests) == [x[side + "Reply"] for x in steps]
    for row in (saved(512), saved(19, 300001)):
        stopped = mapped(a, change, b, population([row]), 3)
        assert not stopped["search"]["solverFailed"] and "witness" not in stopped
    # An omitted or stale case must stop review before counting.
    stale = deepcopy(data)
    stale["current"] = deepcopy(data["current"])
    stale["current"]["rows"][1]["saved"]["ageMs"] += 1
    for bad in (stale, dict(data, roster=["A"])):
        held = mapped(a, change, b, bad, 1)
        assert "search" not in held and "witness" not in held
    print("Both packed policies replayed 351 and 512 calls. Call 513, overdue and stale cases held.")


def barrier(tmp):
    # The candidate can refuse a fresh filing of 7773. From 7793,
    # endpoints allow the guessed twenty payments but payment 18 fails.
    def block(src):
        return (src.replace("left > 0 ->", "left > 0 and left != 7776 ->")
                .replace("state.left > 0\n", "state.left > 0 and state.left != 7776\n")
                .replace("state.left == 0 must", "state.left == 0 or state.left == 7776 must"))

    a, b = write(tmp, block(before), block(manual))
    held = mapped(a, change, b, population([saved(20)]), 3)
    assert "witness" not in held
    s = held["search"]
    assert 0 < s["refinements"] <= s["loopQueries"] <= s["queries"] <= 512
    assert not s["solverFailed"]
    for plan, tag in ((pack(a), "Waiting"), (pack(b), "Initial")):
        fields = dict(left=7776)
        if tag == "Waiting":
            fields["round"] = 1
        stopped, = run(plan, dict(state=tag, fields=fields, ageMs=300000, stack=[], event="Office.Pay"))
        assert stopped["reason"] == "Paid" and stopped["fields"] == fields
    print("Intermediate refusal excluded the count even though both endpoints passed.")


def verify_both(a, b, row, steps):
    replay(pack(a), row["saved"], steps, "before")
    moved = deepcopy(row["saved"])
    for frame in [moved] + moved["stack"]:
        frame["state"] = "Initial"
        assert frame["fields"].pop("round") == 1
    replay(pack(b), moved, steps, "after")


def changed_expiry():
    wake = (folder / "filing-2.fox").read_text()
    wake = wake.replace("emit Clerk.Escalate(round = 1)",
                        "emit Clerk.Escalate(round = (if left == 7773 then 2 else 1))")
    wake = wake.replace("[Clerk.Escalate(round = 1)]",
                        "[Clerk.Escalate(round = (if state.left == 7773 then 2 else 1))]")
    return wake


def histories(tmp):
    def reversible(src, *states):
        rules = "".join(f"  reversible in {tag} on Office.Pay\n" for tag in states)
        return scaled(src) + "\nundo {\n" + rules + "}\n"

    a, b = write(tmp, reversible(before, "Waiting"), reversible(manual, "Initial", "Appeal"))
    row = case("A", "Waiting", 300000, round=1, left=3)
    row["saved"]["stack"] = [dict(state="Waiting", fields=dict(round=1, left=7785))]
    steps = witness(a, b, population([row]), 12)
    assert len(steps) == 14 and steps[0]["event"] == "undo"
    assert [len(x["beforeReply"]["stack"]) for x in steps[1:-1]] == list(range(1, 13))
    assert steps[-1]["afterReply"]["reason"] == "Manual"
    verify_both(a, b, row, steps)

    # All twelve ordinary calls are legal at the last on-time instant.
    # Only the following expiry issues different work.
    wake = changed_expiry()
    a, b = write(tmp, before, wake)
    row = saved(12)
    steps = witness(a, b, population([row]), 12)
    assert [x["afterMs"] for x in steps] == [0] * 12 + [1]
    assert steps[-1]["event"] == "wake"
    for side, r in (("before", 1), ("after", 2)):
        assert steps[-1][side + "Reply"]["requests"] == [dict(port="Clerk.Escalate", fields=dict(round=r))]
    verify_both(a, b, row, steps)
    print("Restored and pushed all frames. Checked a later wake against both packed policies.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        lengths(Path(work))
        barrier(Path(work))
        histories(Path(work))
