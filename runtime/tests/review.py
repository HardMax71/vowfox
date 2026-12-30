"""An edition proposal is whole, current, and checked from the actual saved roots."""
from itertools import product
import json
from pathlib import Path
import tempfile

from checkpoints import call, run

guide = Path("scientific-guide/uncertainty")


def review(a, b, raw, code=0):
    out = json.loads(call("migrate", "--json", "--review", "-", a, b, rows=[raw], code=code))
    assert out["status"] == {0: "eligible", 1: "retained", 3: "inconclusive"}[code], out
    assert out["installed"] is out["certified"] is out["contractsCompared"] is False
    assert ("replacement" in out) == (code == 0)
    if code == 0:
        assert out["roster"] == raw["roster"]
        assert out["replacement"]["edition"] == raw["targetEdition"]
        assert out["replacement"]["rows"] == raw["current"]["rows"]
    return out


def population(rows, **more):
    batch = dict(rows=rows, edition=1, **more)
    return dict(roster=[r["caseId"] for r in rows], reviewed=batch, current=batch, targetEdition=2)


def case(name, state, age=0, **fields):
    return dict(caseId=name, revision=5, saved=dict(state=state, ageMs=age, fields=fields, stack=[]))


def inherited(tmp):
    old = guide / "cases/legacy.fox"
    new = tmp / "updated.fox"
    new.write_text(old.read_text().replace("value = quoted", "value = revised")
                   .replace("value = state.quoted", "value = state.revised"))
    assert json.loads(call("diff", "--json", "--exact", old, new))["status"] == "equivalent"
    done = case("A", "Done")
    for x, y in product(range(1, 4), repeat=2):
        live = case("B", "Active", 570, quoted=x, revised=y)
        raw = population([done, live])
        out = review(old, new, raw, int(x != y))
        if x != y:
            assert out["rootCaseId"] == "B"
            step, = out["witness"]["steps"]
            for side, source, value in [("before", old, x), ("after", new, y)]:
                req = step[side + "Request"]
                assert req["ageMs"] >= 570
                actual = json.loads(call("decide", source, "--input", "-", rows=[req]))
                assert actual == step[side + "Reply"]
                assert actual["requests"][0]["fields"]["value"] == value
    snapshot = raw["current"]
    review(old, new, dict(raw, current=dict(snapshot, rows=[live, done])))
    for rows in ([done], [done, done], [done, live, done], [done, dict(live, revision=6)],
                 [done, case("B", "Active", 571, quoted=x, revised=y)]):
        for key in ("current", "reviewed"):
            review(old, new, dict(raw, **{key: dict(snapshot, rows=rows)}), 1)
    for change in (dict(targetEdition=1), dict(roster=["A", "A"]), dict(roster=["A"]),
                   dict(roster=["A", "B", "C"]), dict(current=dict(snapshot, edition=2))):
        review(old, new, dict(raw, **change), 1)
    for field in live["saved"]:
        bad = {k: v for k, v in live["saved"].items() if k != field}
        review(old, new, population([done, dict(live, saved=bad)]), 1)
    review(old, new, population([case("A", "Active", quoted=4, revised=1)]), 1)
    # A change restricted to new business need not disrupt terminal cases.
    new.write_text(old.read_text().replace("revised = quoted", "revised = 1")
                   .replace("revised = event.quoted", "revised = 1"))
    call("diff", "--exact", old, new, code=1)
    review(old, new, population([done]))
    print("Inherited frames disagree on 6/9. Duplicate, stale and incomplete batches withheld.")


def timers():
    old = Path("docs/examples/deadline.fox")
    cases = [case(str(i), "Waiting", n, attempt=1) for i, n in enumerate((0, 300000, 300001))]
    out = review(old, old, population(cases))
    assert len(out["checks"]) == 1
    print("One closure covers three independent ages, preserving each exact reading.")


def linked(tmp):
    old = guide / "editions/Original.fox"
    new = tmp / "updated-flow.fox"
    (tmp / "pass.fox").write_text((old.parent / "pass.fox").read_text())
    new.write_text(old.read_text() + "\n")
    plan = tmp / "old.turn"
    plan.write_text(call("pack", old))
    scope = dict(populationId="lab", edition="1")
    issue = dict(case=1, afterMs=0, event="Pass.Desk.Issue")
    initial = dict(cases=3, scope=scope, history=[], **issue)
    cp = run(plan, initial)[0]["checkpoint"]
    rows = [dict(caseId=k, revision=3) for k in "ABC"]
    raw = dict(population(rows, checkpoint=cp), populationId="lab")
    swapped = dict(raw["current"], rows=rows[::-1])
    review(old, new, dict(raw, reviewed=swapped, current=swapped), 1)
    review(old, new, dict(raw, populationId="other"), 1)
    after = review(old, new, raw)["replacement"]["checkpoint"]
    fresh = tmp / "new.turn"
    fresh.write_text(call("pack", new))
    enter = dict(case=1, cases=3, afterMs=7, event="Pass.Holder.Enter")
    before = run(plan, dict(enter, checkpoint=cp, scope=scope))[0]
    resumed = run(fresh, dict(enter, checkpoint=after, scope=dict(scope, edition="2")))[0]
    assert before.pop("checkpoint") != resumed.pop("checkpoint") and before == resumed
    new.write_text(old.read_text().replace("Seats 3", "Seats 2"))
    out = review(old, new, raw, 1)
    witness = out["witness"]
    assert len(witness["steps"]) == 5
    fresh.write_text(call("pack", new))
    for side, policy in [("before", plan), ("after", fresh)]:
        history = [issue]
        for step in witness["steps"]:
            reply, = run(policy, dict(step, cases=3, history=history))
            history = reply.pop("history")
        assert reply == witness[side]
    print("Whole linked checkpoint resumed. Capacity disagreement replayed after five further arrivals.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        inherited(Path(folder))
        timers()
        linked(Path(folder))
