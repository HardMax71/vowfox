"""An edition proposal is whole, current, and checked from the actual saved roots."""
from itertools import product
import json
from copy import deepcopy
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


def certificate(tmp, old, new, raw, expected, protocol):
    data = tmp / "roster.json"
    a, b = tmp / "approved.turn", tmp / "candidate.turn"
    data.write_text(json.dumps(raw))
    for plan, src in ((a, old), (b, new)):
        plan.write_text(call("pack", src))
    cert = json.loads(call("migrate", "--json", "--review", data, "--certificate", old, new))
    assert cert["format"] == f"vowfox.{protocol}-review/1"
    assert cert["replacement"] == expected["replacement"]

    def verify(evidence, code=1):
        checked = json.loads(call("migrate", "--json", "--verify-review", data, "-", a, b,
                                  rows=[evidence], code=code))
        if code:
            assert checked["status"] == "failed" and "replacement" not in checked
        else:
            assert checked["status"] == "verified" and not checked["installed"]
            assert checked["replacement"] == expected["replacement"]

    verify(cert, 0)
    # A proposal can name an arbitrary path. It must never be opened.
    verify(dict(cert, file="../never-read-this"), 0)
    edited = deepcopy(cert)
    edited["replacement"]["rows"].pop()
    verify(edited)
    stale = deepcopy(raw)
    stale["current"] = deepcopy(raw["current"])
    stale["current"]["rows"][0]["revision"] += 1
    data.write_text(json.dumps(stale))
    verify(dict(cert, snapshot=stale))
    data.write_text(json.dumps(raw))
    if protocol == "linked":
        altered = deepcopy(cert)
        altered["replacement"]["checkpoint"] = raw["current"]["checkpoint"]
        verify(altered)
    return cert, b, verify


def independent_source(tmp, old, new, raw):
    data = tmp / "export.json"
    src = tmp / "source.json"
    reference = {k: raw[k] for k in ("roster", "populationId", "current") if k in raw}
    src.write_text(json.dumps(reference))
    data.write_text(json.dumps(raw))
    approved, candidate = tmp / "from.turn", tmp / "to.turn"
    approved.write_text(call("pack", old))
    candidate.write_text(call("pack", new))
    args = ("migrate", "--json", "--review", data, "--against", src)
    cert = json.loads(call(*args, "--certificate", old, new))
    assert cert["sourceCompared"] and not cert["installed"]
    verify = ("migrate", "--json", "--verify-review", data)
    plans = ("-", approved, candidate)
    result = json.loads(call(*verify, "--against", src, *plans, rows=[cert]))
    assert result["sourceCompared"] and result["status"] == "verified"
    call(*verify, *plans, rows=[cert], code=1)

    def rejected(control, cause):
        src.write_text(json.dumps(control))
        failure = json.loads(call(*args, old, new, code=1))
        assert not failure["installed"] and failure["status"] == "retained"
        assert "replacement" not in failure and cause in failure["reason"], failure
        check = json.loads(call(*verify, "--against", src, *plans, rows=[cert], code=1))
        assert "replacement" not in check

    rejected(dict(reference, roster=[]), "roster")
    for field in ("revision", "duplicate", "edition"):
        altered = deepcopy(reference)
        current = altered["current"]
        first = current["rows"][0]
        if field == "revision":
            first["revision"] += 1
        elif field == "duplicate":
            current["rows"].append(first)
        else:
            current["edition"] += 1
        rejected(altered, {"revision": first["caseId"], "duplicate": "roster", "edition": "edition"}[field])
    if "populationId" in raw:
        rejected(dict(reference, populationId="other"), "population ID")
        rejected(dict(reference, current=dict(reference["current"], checkpoint={})), "checkpoint")
    elif old.name == "quote.fox":
        # The export rounded away the old ceiling on both copies of the saved job.
        for key in ("ceiling", "ageMs", "stack"):
            original = deepcopy(reference)
            row = original["current"]["rows"][0]
            if key == "ceiling":
                row["saved"]["fields"][key] += 1
            elif key == "ageMs":
                row["saved"][key] += 1
            else:
                row["saved"][key] = [dict(state="Done",fields={})]
            rejected(original, row["caseId"])


def wide_quotes(tmp):
    folder = guide / "quotes"
    approved, candidate = folder / "quote.fox", folder / "revision.fox"
    method = "inductive field equalities"
    for top in (179, 10000):
        a, b = tmp / "a.fox", tmp / "b.fox"
        for original, copy in [(approved, a), (candidate, b)]:
            copy.write_text(original.read_text().replace("10000", str(top)))
        fresh = json.loads(call("diff", "--exact", "--json", a, b))
        assert fresh["method"] == method and len(fresh["checks"][0]["equalities"]) == 3
        assert fresh["contractsCompared"] is False
    legacy = json.loads((folder / "population.json").read_text())
    bad = review(approved, candidate, legacy, code=1)
    assert bad["rootCaseId"] == "job-1" and bad["witness"]["difference"] == "work"
    assert len(bad["witness"]["steps"]) == 2
    raw = population([case("other", "Active", quoted=7, revised=7, ceiling=7)])
    good = review(approved, candidate, raw)
    assert good["checks"][0]["method"] == method
    certificate(tmp, approved, candidate, raw, good, "ordinary")
    independent_source(tmp, approved, candidate, raw)
    both = population(raw["current"]["rows"] + legacy["current"]["rows"])
    assert review(approved, candidate, both, code=1)["rootCaseId"] == "job-1"
    print("Inductive comparison accepted wide quotes and retained the entire mixed roster.")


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
    cert, plan, verify = certificate(tmp, a, b, raw, result, "ordinary")
    b.write_text(a.read_text().replace("< 5000", "<= 5000").replace(">= 5000", "> 5000"))
    # Matching both copies of a plan cannot authorise different decisions.
    plan.write_text(call("pack", b))
    verify(dict(cert, after=json.loads(plan.read_text())))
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


def ordinary_overdue(tmp):
    old = Path("docs/examples/handoff.fox")
    new = tmp / "short.fox"
    new.write_text(old.read_text().replace("5min", "4min"))
    late = case("expired", "Waiting", 300001)
    last = case("on time", "Waiting", 300000)
    jobs = population([late, case("complete", "Done", 7)])
    good = review(old, new, jobs)
    assert good["checks"][0]["method"] == "overdue first turn"
    assert good["checks"][0]["ageMs"] == 300001
    certificate(tmp, old, new, jobs, good, "ordinary")
    # Dedupe on frame alone would approve one ordering of the same two rows.
    for rows in ([late, last], [last, late]):
        stopped = review(old, new, population(rows), 1)
        assert stopped["rootCaseId"] == "on time"
        assert stopped["witness"]["steps"][0]["afterMs"] == 0
    print("A changed period requires distinct proofs for identical records at different ages.")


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
    # From fresh the period differs. Here the remaining delay is already
    # zero in both editions, so B has the same exclusive right to act.
    child.write_text(source.replace("5min", "4min"))
    fresh = json.loads(call("diff", "--exact", "--json", old, new, code=1))
    assert fresh["status"] == "changed" and fresh["changes"][0]["kind"] == "execution_trace"
    result = review(old, new, raw)
    assert result["checks"] == [dict(method="pending wake closure", states=2, transitions=1)]
    certificate(tmp, old, new, raw, result, "linked")
    independent_source(tmp, old, new, raw)
    earlier = dict(population([dict(caseId="A", revision=1)], checkpoint=prior), populationId="clock")
    step, = review(old, new, earlier, 1)["witness"]["steps"]
    assert step["afterMs"] == 240001 and step["difference"] == "availability"
    updated = result["replacement"]["checkpoint"]
    plans[1].write_text(call("pack", new))
    for plan, checkpoint, edition in zip(plans, [cp, updated], ["1", "2"]):
        query = dict(first["pendingWake"], cases=1, scope=dict(scope, edition=edition), checkpoint=checkpoint)
        for override in [dict(afterMs=1), dict(event="A.wake"), dict(event="B.AI.Answer")]:
            error, = run(plan, dict(query, **override), code=1)
            assert "error" in error and "checkpoint" not in error
        final, = run(plan, query)
        cp_after = final.pop("checkpoint")
        assert final == replies[0]
        late, = run(plan, dict(query, checkpoint=cp_after, afterMs=10**30, event="Start.Desk.Open"))
        assert late["decision"] == "blocked" and late["checkpoint"] == cp_after

    # A zero delay and an unchanged next state do not suffice. The order
    # and contents of the work from the wake are observable too.
    child.write_text(source.replace("5min", "4min").replace(
        "4min -> Queued emit Human.Assign", "4min -> Queued").replace(
        "4min must commit Queued requests exactly [Human.Assign]",
        "4min must commit Queued requests exactly []"))
    step, = review(old, new, raw, 1)["witness"]["steps"]
    assert step["event"] == "B.wake" and step["difference"] == "work"
    assert step["beforeReply"] == replies[0] and step["afterReply"]["requests"] == []
    print("A shorter timer preserves an overdue wake. Late admission and changed work still block replacement.")


def filing(tmp):
    # Both timed roles can finish while a separate filing remains possible.
    sign = """module Test.Filing
key File
source Desk = File
sink Records = Save
process Register by File {
  state Filed
  start Desk.File -> Filed emit Records.Save
  otherwise reject Closed
}
contracts complete otherwise reject Closed
contract Finish {
  in fresh on Desk.File must commit Filed requests exactly [Records.Save]
}
"""
    src = Path("runtime/tests/tied")
    flow = ((src / "flow.fox").read_text().replace("  link Start.Queue.First",
            "  use Test.Filing as Final finish Filed\n  link Start.Queue.First")
            .replace("  accept ", "  offer ").replace("  check possible",
            "  offer Final.Desk.File\n  check possible"))
    handoff = Path("docs/examples/handoff.fox").read_text()
    plans, paths = [], []
    for period in ("5min","4min"):
        d = tmp / f"filing-{period}"
        shutil.copytree(src, d)
        (d / "filing.fox").write_text(sign)
        (d / "handoff.fox").write_text(handoff.replace("5min",period))
        source = d / "flow.fox"
        source.write_text(flow)
        paths.append(source)
        plan = d / "flow.turn"
        plan.write_text(call("pack", source))
        plans.append(plan)
    scope = dict(populationId="filing", edition="1")
    initial = dict(cases=1, case=1, scope=scope)
    begin, = run(plans[0], dict(initial, afterMs=0, history=[], event="Start.Desk.Open"))
    cut, = run(plans[0], dict(initial, checkpoint=begin["checkpoint"], afterMs=300001, event="A.wake"))
    assert cut["pendingWake"]["event"] == "B.wake"
    raw = dict(population([dict(caseId="A", revision=2)], checkpoint=cut["checkpoint"]), populationId="filing")
    proposal = review(*paths, raw)
    assert proposal["checks"][0]["method"] == "wake and offer closure"
    certificate(tmp, *paths, raw, proposal, "linked")
    for edition, plan, batch in zip(("1","2"), plans, (raw["current"],proposal["replacement"])):
        initial = dict(initial, scope=dict(scope, edition=edition), checkpoint=batch["checkpoint"])
        early, = run(plan, dict(initial, afterMs=0, event="Final.Desk.File"), code=1)
        assert "error" in early
        last, = run(plan, dict(initial, afterMs=0, event="B.wake"))
        assert not last["finished"] and last["pendingWake"] is None
        final, = run(plan, dict(initial, checkpoint=last["checkpoint"],
                                afterMs=10**30, event="Final.Desk.File"))
        assert final["finished"] and final["requests"][0]["port"] == "Final.Records.Save"
    (paths[1].parent / "filing.fox").write_text(
        sign.replace(" emit Records.Save", "").replace("[Records.Save]", "[]"))
    held = review(*paths, raw, 1)
    alarm, close = held["witness"]["steps"]
    assert alarm["event"] == "B.wake" and close["event"]["port"] == "Final.Desk.File"
    assert close["difference"] == "work"
    print("A pending wake protects a later filing. Changing the filing blocks the whole proposal.")


def pending_population(tmp):
    # Three timers tie on each job. After A wakes, B and C both remain due.
    source = Path("docs/examples/handoff.fox").read_text()
    old, new = tmp / "three/flow.fox", tmp / "shorter/flow.fox"
    third = source.replace("module Help.Handoff", "module Help.Third")
    for path, duration in [(old, "5min"), (new, "4min")]:
        shutil.copytree("runtime/tests/tied", path.parent)
        (path.parent / "handoff.fox").write_text(source.replace("5min", duration))
        (path.parent / "third.fox").write_text(third.replace("5min", duration))
        start_file = path.parent / "start.fox"
        start_file.write_text(start_file.read_text().replace("First | Second", "First | Second | Third").replace(
            "emit Queue.Second", "emit Queue.Second emit Queue.Third").replace(
            "Queue.Second]", "Queue.Second, Queue.Third]"))
        path.write_text(path.read_text().replace(
            "  link Start.Queue.First", "  use Help.Third as C finish Done | Queued\n  link Start.Queue.First").replace(
            "  accept Start.Desk.Open", "  link Start.Queue.Third -> C.Desk.Ask\n  accept Start.Desk.Open").replace(
            "check possible(finished)", "check 2 cases possible(A.Queued[1] and B.Queued[2])"))

    plan = old.with_suffix(".turn")
    plan.write_text(call("pack", old))
    scope = dict(populationId="two", edition="1")

    def step(cp, case, event, ms=0):
        prior = dict(history=[]) if cp is None else dict(checkpoint=cp)
        request = dict(prior, scope=scope, cases=2, case=case, event=event, afterMs=ms)
        reply, = run(plan, request)
        return reply["checkpoint"]

    def roster(cp, x, y):
        rows = [dict(caseId="X", revision=x), dict(caseId="Y", revision=y)]
        return dict(population(rows, checkpoint=cp), populationId="two")

    cp = step(step(None, 1, "Start.Desk.Open"), 1, "A.wake", 300001)
    # Both pending calls agree. The second job can still open and expose
    # the changed deadline, so neither job receives a new checkpoint.
    held = review(old, new, roster(cp, 2, 0), 1)
    assert "checkpoint" not in json.dumps(held)
    trace = held["witness"]["steps"]
    assert [(s["case"], s["event"]) for s in trace[:2]] == [(1, "B.wake"), (1, "C.wake")]
    assert trace[-1]["case"] == 2 and trace[-1]["difference"] == "availability"

    cp = step(step(cp, 1, "B.wake"), 1, "C.wake")
    cp = step(step(cp, 2, "Start.Desk.Open"), 2, "A.wake", 300001)
    raw = roster(cp, 4, 2)
    result = review(old, new, raw)
    assert result["checks"] == [dict(method="pending wake closure", states=3, transitions=2)]
    stale = dict(raw, current=roster(cp, 3, 2)["current"])
    assert "stale" in review(old, new, stale, 1)["reason"]

    # Every active timer still reads zero. C now has priority over B.
    (new.parent / "third.fox").write_text(third.replace("5min", "3min"))
    changed, = review(old, new, raw, 1)["witness"]["steps"]
    assert changed["case"] == 2 and changed["afterMs"] == 0 and changed["event"] == "C.wake"
    assert "beforeError" in changed and changed["afterReply"]["decision"] == "commit"
    print("Two forced wakes preserve the whole roster only when priority and the other job agree.")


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
    independent_source(tmp, old, new, raw)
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
        wide_quotes(Path(folder))
        inherited(Path(folder))
        amounts(Path(folder))
        timers()
        linked(Path(folder))
        ordinary_overdue(Path(folder))
        pending_wake(Path(folder))
        pending_population(Path(folder))
        filing(Path(folder))
        receipts(Path(folder))
