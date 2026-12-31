"""Differential replay. Enumerate every order and integer placement on tiny windows."""
import json
from itertools import permutations, product
from pathlib import Path
import tempfile

from checkpoints import call, run

examples = Path("docs/examples")
sample = json.loads((examples / "replay/race.json").read_text())
fresh = dict(state="fresh", fields={}, stack=[], ageMs=0)
ready = sample["calls"][0]["event"]


def clock(label, lo, hi, event, **facts):
    return dict(id=label, fromMs=lo, toMs=hi, event=event, confirmed=facts)


def history(src, data, status):
    code = dict(consistent=0, ambiguous=1, inconsistent=1, invalid=2, inconclusive=3)
    result = json.loads(call("replay", "--history", src, "-", "--json", rows=[data], code=code[status]))
    assert result["status"] == status, result
    return result


def verdict(row, reply):
    if "observed" in row:
        return reply == row["observed"]
    for k, v in row["confirmed"].items():
        ports = [w["port"] for w in reply["requests"]]
        if k == "requestPorts":
            if ports != v:
                return False
        elif k == "hasRequest":
            if v not in ports:
                return False
        elif reply.get(k) != v:
            return False
    return True


def legal(log, keys, times):
    if set(keys) != set(times) or len(keys) != len(log["calls"]):
        return False
    if any(not c["fromMs"] <= times[c["id"]] <= c["toMs"] for c in log["calls"]):
        return False
    if [times[k] for k in keys] != sorted(times.values()):
        return False
    for link in log.get("links", []):
        a, b = link["before"], link["after"]
        gap = times[b] - times[a]
        if keys.index(a) >= keys.index(b) or gap < link.get("minMs", 0) or gap > link.get("maxMs", gap):
            return False
    return True


def request(prior, delta, event):
    return dict(state=prior["state"], fields=prior["fields"], stack=prior["stack"],
                ageMs=prior["ageMs"] + delta, event=event)


def replayed(log, report, plan):
    rows = {r["id"]: r for r in log["calls"]}
    for kind, expected in (("matching", True), ("contrary", False)):
        steps = report[kind]
        if not steps:
            continue
        keys = [s["id"] for s in steps]
        times = {s["id"]: s["atMs"] for s in steps}
        assert legal(log, keys, times)
        replies = run(plan, *(step["request"] for step in steps))
        prior, previous, ok = log["initial"], 0, True
        for step, reply in zip(steps, replies, strict=True):
            row = rows[step["id"]]
            assert request(prior, step["atMs"] - previous, row["event"]) == step["request"]
            assert step["reply"] == reply
            matches = verdict(row, reply)
            assert matches == (not step["mismatches"])
            ok &= matches
            prior, previous = reply, step["atMs"]
        assert ok is expected


def brute(log, plan):
    rows = {r["id"]: r for r in log["calls"]}
    windows = [range(r["fromMs"], r["toMs"]+1) for r in rows.values()]
    schedules = [(order, times) for points in product(*windows)
                 if (times := dict(zip(rows, points, strict=True)))
                 for order in permutations(rows) if legal(log, order, times)]
    assert schedules
    prior = [log["initial"]] * len(schedules)
    matches = [True] * len(schedules)
    for i in range(len(rows)):
        batch = []
        for state, (order, times) in zip(prior, schedules, strict=True):
            delta = times[order[i]] - (times[order[i-1]] if i else 0)
            batch.append(request(state, delta, rows[order[i]]["event"]))
        prior = run(plan, *batch)
        for j, (order, _) in enumerate(schedules):
            matches[j] &= verdict(rows[order[i]], prior[j])
    return len(matches), any(matches), all(matches)


def compare(src, plan, data):
    count, possible, universal = brute(data, plan)
    status = "consistent" if universal else "ambiguous" if possible else "inconsistent"
    result = history(src, data, status)
    assert (result["possible"], result["universal"]) == (possible, universal)
    assert bool(result["matching"]) == possible and bool(result["contrary"]) != universal
    replayed(data, result, plan)
    return count


def pack(src, tmp):
    plan = tmp / (src.stem + ".turn")
    plan.write_text(call("pack", src))
    return plan


def timed(tmp):
    src = examples / "deadline.fox"
    plan = pack(src, tmp)
    total = compare(src, plan, sample)
    first, second = sample["calls"]
    # A time tie does not decide the order. Known precedence can resolve it.
    tied = dict(sample, calls=[dict(row, fromMs=1, toMs=1) for row in (first, second)])
    for links in ([], [dict(before="reply", after="retry")], [dict(before="retry", after="reply")]):
        total += compare(src, plan, dict(tied, links=links))
    # A same-stage retry must not restart the timer.
    calls = [clock("a", 0, 1, "Desk.Retry", requestPorts=["AI.Cancel", "AI.Draft"]),
             clock("b", 2, 2, ready, decision="reject", hasRequest="People.Assign")]
    total += compare(src, plan, dict(sample, calls=calls))
    # After a reset, the last exact age pins the time of the earlier call.
    opened = clock("open", 0, 2, "Desk.Ask", decision="commit")
    arrived = clock("arrive", 1, 3, ready, state="Answered")
    for gap in (None, 0, 1, 2, 3):
        wake, = run(plan, dict(fresh, state="Answered", ageMs=1, event="wake"))
        log = dict(initial=fresh, calls=[opened, arrived, dict(id="w", fromMs=3, toMs=3,
                                                             event="wake", observed=wake)])
        if gap is not None:
            log["links"] = [dict(before="arrive", after="w", minMs=gap, maxMs=gap)]
        if gap != 3:
            total += compare(src, plan, log)
        else:
            history(src, log, "invalid")
    # All fields of a raw answer are evidence, including work emitted before a refusal.
    late, = run(plan, dict(sample["initial"], ageMs=300001, event=ready))
    for reply in [late, dict(late, requests=[]), dict(late, answers=late["answers"][1:]),
                  dict(late, wakeInMs=10), dict(late, ageMs=1)]:
        row = dict(id="r", fromMs=1, toMs=3, event=ready, observed=reply)
        total += compare(src, plan, dict(sample, calls=[row]))
    # No per-tick enumeration. The correlation removes the only late placements.
    calls = [clock("a", 0, 10**12, "Desk.Ask", state="Waiting"),
             clock("b", 300000, 10**12+300000, ready, state="Answered")]
    for gap, status in [(None, "ambiguous"), (300000, "consistent"), (300001, "inconsistent")]:
        links = [] if gap is None else [dict(before="a", after="b", minMs=gap, maxMs=gap)]
        log = dict(initial=fresh, calls=calls, links=links)
        replayed(log, history(src, log, status), plan)

    for bad in [dict(first, event="Unknown"), dict(first, fromMs=5),
                dict(first, confirmed={}), dict(first, observed=late),
                dict(first, confirmed={"wakeInMs": 0}), dict(first, id=" ")]:
        history(src, dict(sample, calls=[bad]), "invalid")
    history(src, dict(sample, calls=[first, first]), "invalid")
    for ms in (-1, 0.25, "1", None, True):
        history(src, dict(sample, calls=[dict(first, fromMs=ms)]), "invalid")
    history(src, dict(tied, links=[dict(before="reply", after="retry", minMs=1)]), "invalid")
    history(src, dict(tied, links=[dict(before="r", after="retry")]), "invalid")
    history(src, dict(tied, links=[dict(before="retry", after="reply"),
                                   dict(before="reply", after="retry")]), "invalid")
    # Both orders have the same earliest saved reply and remaining ID.
    # A before B forces A to time zero. Only B first permits A at 1 ms
    # and thus the contrary observation at 2 ms. Merging by state loses it.
    correlated = dict(initial=sample["initial"], calls=[
        clock("a", 0, 1, "wake", decision="idle"),
        clock("b", 0, 0, "wake", decision="idle"),
        clock("c", 1, 2, ready, decision="commit")], links=[
            dict(before="a", after="c", minMs=1, maxMs=1), dict(before="b", after="c")])
    total += compare(src, plan, correlated)
    contrary = history(src, correlated, "ambiguous")["contrary"]
    assert [(s["id"], s["atMs"]) for s in contrary] == [("b", 0), ("a", 1), ("c", 2)]
    for missing in (dict(late, answers=[{}]), dict(late, requests=[{"port": "People.Assign"}]),
                    dict(late, requests=[{"port": "Unknown", "fields": {}}])):
        history(src, dict(sample, calls=[dict(row, observed=missing)]), "invalid")
    for size in (9, 64, 256):
        log = dict(initial=fresh, calls=[clock(str(i), 0, 0, "wake", decision="idle") for i in range(size)])
        result = history(src, log, "consistent")
        assert result["simultaneous"] == size and not result["regions"]
        replayed(log, result, plan)
    # All 32,640 precedence pairs, with the last input forced to go first.
    linked = log["calls"]
    dense = dict(initial=fresh, calls=linked, links=[dict(before=b["id"], after=a["id"])
                                                   for i, a in enumerate(linked) for b in linked[i+1:]])
    order = history(src, dense, "consistent")["matching"]
    assert [s["id"] for s in order] == [c["id"] for c in reversed(linked)]
    flexible = dict(log, calls=[dict(c, toMs=10**12) for c in log["calls"]])
    assert history(src, flexible, "consistent")["stable"] == 256
    too_many = dict(log, calls=log["calls"] + [clock("extra", 0, 0, "wake", decision="idle")])
    report = history(src, too_many, "inconclusive")
    assert "universal" not in report and "possible" not in report
    # A shared instant can still have multiple outcomes, including a
    # reset. A correction to just one observation must defeat the shortcut.
    both = dict(initial=fresh, calls=[clock("a", 9, 9, "Desk.Ask", decision="commit"),
                                     clock("b", 9, 9, "Desk.Ask", decision="reject")])
    total += compare(src, plan, both)
    assert history(src, both, "ambiguous")["simultaneous"] == 0
    batch(src, plan, flexible, both, too_many)
    print(total, "concrete timed schedules agree with symbolic replay.")


def batch(src, plan, good, mixed, too_many):
    no = dict(initial=fresh, calls=[clock("a", 0, 0, "wake", decision="commit")])
    for extra, status in ((good, "consistent"), (no, "inconsistent"),
                          (mixed, "ambiguous"), (too_many, "inconclusive")):
        inputs = [dict(good, caseId="x"), dict(extra, caseId="y")]
        report = history(src, dict(cases=inputs), status)
        if status == "inconclusive":
            assert "universal" not in report and "possible" not in report
        else:
            assert report["possible"] == (status != "inconsistent")
            assert report["universal"] == (status == "consistent")
        for log, item in zip(inputs, report["cases"], strict=True):
            assert log["caseId"] == item["caseId"]
            replayed(log, item, plan)
    full = [dict(good, caseId=str(i)) for i in range(4)]
    result = history(src, dict(cases=full), "consistent")
    assert result["batchLimit"] == sum(len(c["matching"]) for c in result["cases"]) == 1024
    overflow = history(src, dict(cases=full + [dict(no, caseId="extra")]), "inconclusive")
    assert not {"possible", "universal", "cases"}.intersection(overflow)
    history(src, dict(cases=[inputs[0]] * 2), "invalid")
    history(src, dict(cases=[]), "invalid")
    history(src, dict(cases=[dict(no, caseId="z", links=[dict(before="a", after="b")]),
                             dict(mixed, caseId="w")]), "invalid")
    history(src, dict(cases=[dict(no, caseId="z")], links=[]), "invalid")
    assert len(history(src, dict(cases=[dict(no, caseId=str(i)) for i in range(80)]),
                       "inconsistent")["cases"]) == 80


def reservations(src, plan):
    def group(n):
        return dict(initial=dict(state="Draft", fields=dict(limit=512, used=0), ageMs=0, stack=[]),
                    calls=[clock(str(i), 4, 4, dict(port="Owner.Reserve", fields=dict(units=1)),
                                 decision="commit") for i in range(n)])
    data = group(64)
    result = history(src, data, "consistent")
    assert result["simultaneous"] == 64
    assert result["matching"][-1]["reply"]["fields"]["used"] == 64
    replayed(data, result, plan)
    ordered = dict(data, calls=[dict(row, fromMs=2*i, toMs=2*i+1) for i, row in enumerate(data["calls"])])
    replayed(ordered, history(src, ordered, "consistent"), plan)
    for n in (6, 9):
        data = group(n)
        data["calls"][-1]["event"]["fields"]["units"] = 2
        report = history(src, data, "consistent" if n == 6 else "inconclusive")
        if n == 6:
            assert report["reused"]
        else:
            assert report["regions"] == report["regionLimit"]
            assert "universal" not in report and "possible" not in report
        replayed(data, report, plan)


def other_cases(tmp):
    src = examples / "replay/invoices.fox"
    plan = pack(src, tmp)
    # The seven tied items from the public projection. Both receipts can go first.
    calls = [clock("g", 0, 0, "Goods.Record", decision="commit"),
             clock("i", 0, 0, "Invoice.Enter", decision="commit"),
             clock("c", 1, 1, "Invoice.Clear", decision="commit")]
    for c in (0, 1, 2):
        data = dict(initial=fresh, calls=[dict(calls[0], toMs=1), calls[1], dict(calls[2], fromMs=c, toMs=c)])
        compare(src, plan, data)
    log = dict(initial=fresh, calls=calls)
    assert compare(src, plan, log) == 2
    src = examples / "budget.fox"
    plan = pack(src, tmp)
    reservations(src, plan)
    saved = dict(state="Draft", fields=dict(limit=10, used=6), ageMs=3,
                 stack=[dict(state="Draft", fields=dict(limit=10, used=4))])
    data = dict(initial=saved, calls=[clock("u", 0, 0, "undo", decision="commit"),
                                      clock("p", 0, 1, "Owner.Publish", state="Published")])
    compare(src, plan, data)
    print("Both receipt orders, a disputed clearance, and an undo race replayed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        timed(Path(folder))
        other_cases(Path(folder))
