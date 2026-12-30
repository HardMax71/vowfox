"""Cross-check linked decision equivalence and saved clock witnesses on packed plans."""
import json
from pathlib import Path
import tempfile

from checkpoints import call, run
from comparison import compare
from review import population, review

base = Path("scientific-guide/uncertainty/cold-chain")
original = base / "flow.fox"
inspection = (base / "inspection.fox").read_text()
scope = dict(populationId="depot", edition="1")
register = "Gate.Dock.Register"
note = "Gate.Dock.Note"


def variant(folder, text):
    folder.mkdir()
    flow = folder / "flow.fox"
    flow.write_text(original.read_text())
    (folder / "inspection.fox").write_text(text)
    return flow


def pack(tmp, name, flow):
    plan = tmp / f"{name}.turn"
    plan.write_text(call("pack", flow))
    return plan


def row(k, event, delay=0):
    return dict(case=k, event=event, afterMs=delay)


def read(n):
    return dict(port="Gate.Probe.Read", fields=dict(celsius=n))


def snapshot(plan, inputs):
    query = dict(inputs[-1], cases=2, history=inputs[:-1], scope=scope)
    reply, = run(plan, query)
    roster = [dict(caseId=key, revision=sum(r["case"] == i for r in inputs))
              for i, key in enumerate(("A", "B"), 1)]
    return dict(population(roster, checkpoint=reply["checkpoint"]), populationId="depot")


def resume(plan, batch, inputs):
    owner = dict(scope, edition=str(batch["edition"]))
    replies = run(plan, *(dict(x, cases=2, checkpoint=batch["checkpoint"], scope=owner) for x in inputs))
    for reply in replies:
        reply.pop("checkpoint")
    return replies


def preserved(tmp, old):
    text = inspection.replace("5min", "300000ms").replace("when celsius < 8", "when not (celsius >= 8)")
    after = variant(tmp / "rewrite", text)
    new = pack(tmp, "after", after)
    result = compare(original, after, 0, exact=True)
    assert result["method"] == "linked decision agreement" and result["contractsCompared"] is False
    check, = result["checks"]
    assert check["sizes"] == [1, 2] and check["cells"] == 2
    # The first shipment has one millisecond left. Only the selected case ages.
    raw = snapshot(old, [row(1, register), row(2, register), row(1, note, 300000)])
    result = review(original, after, raw)
    assert result["checks"] == [dict(check, sizes=[2])]
    current, target = raw["current"], result["replacement"]
    assert current["checkpoint"]["data"] == target["checkpoint"]["data"]
    assert current["checkpoint"]["source"] != target["checkpoint"]["source"]
    probes = []
    for case, last in [(1, 0), (2, 300000)]:
        for age in sorted({0, max(0, last-1), last}):
            probes.extend(row(case, read(n), age) for n in range(13))
            probes.append(row(case, note, age))
        probes.extend(row(case, "Gate.wake", delay) for delay in (last+1, 10**30))
    left = resume(old, current, probes)
    right = resume(new, target, probes)
    assert left == right
    for request, reply in zip(probes, left, strict=True):
        e = request["event"]
        if e == note:
            until = 1 if request["case"] == 1 else 300001
            assert reply["records"]["Gate"]["wakeInMs"] == until-request["afterMs"]
            assert not reply["finished"]
        else:
            good = isinstance(e, dict) and e["fields"]["celsius"] < 8
            expected = "Gate.Crew.Release" if good else "Gate.Crew.Inspect"
            assert reply["finished"] and [r["port"] for r in reply["requests"]] == [expected]
    print(f"Two cases, independent ages, {len(probes)} matching calls through both checkpoints.")


def replay(plan, prior, step, side):
    req = step[side+"Request"]
    assert "checkpoint" not in req and "history" not in req
    args = dict(req, history=prior)
    args.pop("scope")
    if side+"Error" in step:
        assert run(plan, args, code=1) == [{"error": step[side+"Error"]}]
        return prior
    reply, = run(plan, args)
    history = reply.pop("history")
    assert reply == step[side+"Reply"]
    return history


def changed(tmp, old):
    # A threshold loss after a new input exercises checkpoint chaining. Both
    # sides agree on Register, then disagree on the current measurement.
    after = variant(tmp / "changed", inspection.replace("< 8", "< 7").replace(">= 8", ">= 7"))
    new = pack(tmp, "changed", after)
    history = [row(1, register), row(1, read(1))]
    raw = snapshot(old, history)
    out = review(original, after, raw, 1)
    assert "checkpoint" not in json.dumps(out)
    trace = out["witness"]
    assert trace["difference"] == "work" and trace["start"] == "saved state"
    first, second = trace["steps"]
    assert first["case"] == second["case"] == 2 and second["event"] == read(7)
    for side, plan in [("before", old), ("after", new)]:
        prior = history
        for step in trace["steps"]:
            prior = replay(plan, prior, step, side)

    # At exactly 300001 ms the old deadline wins. The other edition still
    # permits an arrival. Re-drive both complete schedules independently.
    later = variant(tmp / "later", inspection.replace("5min", "6min"))
    late = pack(tmp, "later", later)
    history = [row(1, register), row(2, register), row(1, note, 300000)]
    raw = snapshot(old, history)
    out = review(original, later, raw, 1)
    trace = out["witness"]
    assert "checkpoint" not in json.dumps(out)
    assert trace["difference"] == "availability"
    step, = trace["steps"]
    assert step["case"] == 1 and step["afterMs"] == 1
    scheduled = trace["afterScheduling"]
    for side, plan in [("before", old), ("after", late)]:
        replay(plan, history, step, side)
        prior = history
        for exchange in scheduled[side]:
            prior = replay(plan, prior, {side+"Request": exchange["request"], side+"Reply": exchange["reply"]}, side)
    assert scheduled["before"][0]["request"]["event"] == "Gate.wake"
    assert scheduled["beforeWork"][0]["port"] == "Gate.Crew.Inspect"
    assert scheduled["afterWork"] == []
    raw["current"] = dict(raw["current"], rows=raw["current"]["rows"][1:])
    assert "witness" not in review(original, later, raw, 1)
    print("Replayed a two-call loss and a deadline race. No candidate checkpoint escaped refusal.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as path:
        tmp = Path(path)
        old = pack(tmp, "before", original)
        preserved(tmp, old)
        changed(tmp, old)
