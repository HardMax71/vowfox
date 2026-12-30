"""An edition proposal is whole, current, and checked from the actual saved roots."""
from itertools import product
import json
import shutil
from pathlib import Path
import tempfile

from checkpoints import call, run, start, count, edit

guide = Path("scientific-guide/uncertainty")


def review(a, b, raw, code=0):
    out = json.loads(call("migrate", "--json", "--review", "-", a, b, rows=[raw], code=code))
    assert out["status"] == {0: "eligible", 1: "retained", 3: "inconclusive"}[code], out
    assert out["installed"] is out["certified"] is out["contractsCompared"] is False
    assert ("replacement" in out) == (code == 0)
    if code == 0:
        assert out["roster"] == raw["roster"]
        assert out["replacement"]["edition"] == raw["targetEdition"]
        for arow, brow in zip(out["replacement"]["rows"], raw["current"]["rows"], strict=True):
            if "format" in brow.get("saved", {}):
                assert arow["saved"]["data"] == brow["saved"]["data"]
                assert dict(arow, saved=brow["saved"]) == brow
            else:
                assert arow == brow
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


def amounts(tmp):
    a = Path("docs/examples/limit.fox")
    b = tmp / "limit.fox"
    b.write_text(a.read_text().replace("< 5000", "<= 4999").replace(">= 5000", "> 4999"))
    raw = population([case("A", "fresh"), case("B", "Review")])
    result = review(a, b, raw)
    assert all(c["method"] == "symbolic guards" for c in result["checks"])
    b.write_text(a.read_text().replace("< 5000", "<= 5000").replace(">= 5000", "> 5000"))
    trace = review(a, b, raw, 1)["witness"]
    assert trace["probe"]["request"]["event"]["fields"] == {"amount": 5000}
    # The sampled search cannot release even a terminal population.
    review(a, b, population([case("B", "Review")]), 3)
    print("Symbolic machine equality covers the roster. A sample alone cannot authorise release.")


def timers():
    old = Path("docs/examples/deadline.fox")
    cases = [case(str(i), "Waiting", n, attempt=1) for i, n in enumerate((0, 300000, 300001))]
    out = review(old, old, population(cases))
    assert len(out["checks"]) == 1
    print("One closure covers three independent ages, preserving each exact reading.")


def pending_wake(tmp):
    source = Path("docs/examples/handoff.fox").read_text()
    old, new = tmp / "early/flow.fox", tmp / "equal/flow.fox"
    for policy, duration in [(old, "5min"), (new, "300000ms")]:
        shutil.copytree("runtime/tests/tied", policy.parent)
        (policy.parent / "handoff.fox").write_text(source.replace("5min ->", duration+" ->"))
    assert json.loads(call("diff", "--exact", "--json", old, new))["method"] == "bound model equality"
    plans = []
    for path in (old, new):
        plan = path.parent / "test.turn"
        plan.write_text(call("pack", path))
        plans.append(plan)
    scope = dict(populationId="clock", edition="1")
    initial = dict(cases=1, case=1, scope=scope)
    opening = dict(initial, afterMs=0, history=[], event="Start.Desk.Open")
    prior = run(plans[0], opening)[0]["checkpoint"]
    first = run(plans[0], dict(initial, checkpoint=prior, afterMs=300001, event="A.wake"))[0]
    assert first["pendingWake"]["event"] == "B.wake"
    cp = first["checkpoint"]
    raw = dict(population([dict(caseId="A", revision=2)], checkpoint=cp), populationId="clock")
    updated = review(old, new, raw)["replacement"]["checkpoint"]
    replies = []
    for plan, checkpoint, edition in zip(plans, [cp, updated], ["1", "2"]):
        query = dict(first["pendingWake"], cases=1, scope=dict(scope, edition=edition), checkpoint=checkpoint)
        answer, = run(plan, query)
        answer.pop("checkpoint")
        replies.append(answer)
    assert replies[0] == replies[1] and replies[1]["pendingWake"] is None
    assert replies[1]["requests"][0]["port"] == "B.Human.Assign"
    # The handler and its independently checked contract can both use ms.
    child = new.parent / "handoff.fox"
    child.write_text(source.replace("5min", "300000ms"))
    same = json.loads(call("diff", "--exact", "--json", old, new))
    assert same["method"] == "linked decision agreement" and not same["contractsCompared"]
    result = review(old, new, raw)
    assert result["checks"][0]["method"] == same["method"]
    updated = result["replacement"]["checkpoint"]
    plans[1].write_text(call("pack", new))
    resumed, = run(plans[1], dict(first["pendingWake"], cases=1, scope=dict(scope, edition="2"),
                                  checkpoint=updated))
    resumed.pop("checkpoint")
    assert resumed == replies[0]
    child.write_text(source.replace("5min", "6min"))
    loss = review(old, new, raw, 1)
    assert "checkpoint" not in json.dumps(loss)
    trace = loss["witness"]
    step, = trace["steps"]
    assert step["event"] == "B.wake" and step["afterMs"] == 0
    assert step["beforeReply"] == replies[0] and "not permitted" in step["afterError"]
    assert trace["wakeOrder"]["after"] == [] and trace["wakeOrder"]["beforeWork"] == replies[0]["requests"]
    # A shorter timer has already expired too. The available evidence
    # establishes neither model agreement nor a loss from this checkpoint.
    child.write_text(source.replace("5min", "4min"))
    review(old, new, raw, 3)
    print("Unit and contract rewrites preserve the pending wake. A lost zero-delay wake blocks release.")


def receipts(tmp):
    old = Path("docs/examples/printing.fox")
    new = tmp / "receipts.fox"
    core = old.read_text().split("history Recount")[0]
    new.write_text(core)
    assert json.loads(call("diff", "--exact", "--json", old, new))["method"] == "bound model equality"
    plans = []
    for i, src in enumerate((old, new)):
        plan = tmp / f"orders{i}.turn"
        plan.write_text(call("pack", src))
        plans.append(plan)
    rows = []
    for name in ("X", "Y"):
        scope = dict(caseId=name, edition="1")
        prior, = run(plans[0], dict(history=[start], **count, scope=scope))
        rows.append(dict(caseId=name, revision=2, saved=prior["checkpoint"]))
    raw = population(rows)
    out = review(old, new, raw)
    for oldrow, newrow in zip(rows, out["replacement"]["rows"]):
        replies = []
        for plan, row, edition in zip(plans, (oldrow, newrow), ("1", "2")):
            scope = dict(caseId=row["caseId"], edition=edition)
            answers = run(plan, *(dict(post, checkpoint=row["saved"], scope=scope)
                                 for post in (count, dict(count, revision=2), dict(edit, revision=2))))
            for answer in answers:
                answer.pop("checkpoint")
            replies.append(answers)
        assert replies[0] == replies[1]
        assert [a.get("reason", a["decision"]) for a in replies[1]] == ["Duplicate", "ConflictingId", "commit"]
    for change in (dict(revision=1), dict(saved=rows[0]["saved"])):
        review(old, new, population([rows[0], dict(rows[1], **change)]), 1)
    new.write_text(core.replace("correct by Press", "correct by Desk"))
    retained = review(old, new, raw, 1)
    assert retained["witness"]["after"]["reason"] == "Unauthorized"
    print("Journal replacement retains receipt targets, exact retries and conflicting reuse.")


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
        amounts(Path(folder))
        timers()
        linked(Path(folder))
        pending_wake(Path(folder))
        receipts(Path(folder))
