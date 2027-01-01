"""An elapsed gap belongs to consecutive public calls, even across a clock reset."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from acceleration import before, change, changed_expiry, folder, manual, saved, write
from checkpoints import call, run
from journals import pack
from live_layout import mapped
from review import case, population
from scheduling import source


def policies(tmp, expiry=False, double=False, reversible=False, deadline="5min"):
    return write(tmp, *(source(s, 0, False, reversible, double).replace("5min", deadline)
                        for s in (before, changed_expiry() if expiry else manual)))


def review(pair, row, low, high, code=1):
    gap = dict(min=low, max=high)
    data = dict(population([row, case("B", "Done")]), callGapMs=gap)
    a, b = pair
    r = mapped(a, change, b, data, code)
    assert r["callGapMs"] == gap
    if "search" in r:
        s = r["search"]
        assert not s["solverFailed"] and s["queries"] <= s["maxQueries"] == 512
        assert s.get("clockUnknown", 0) == 0 and s["replayDeclined"] == 0
    if code == 3:
        assert "witness" not in r and "replacement" not in r
        return []
    assert r["rootCaseId"] == row["caseId"]
    steps = r["witness"]["steps"]
    assert all(low <= x["afterMs"] <= high for x in steps[1:])
    assert all(x["difference"] == "none" for x in steps[:-1])
    assert steps[-1]["difference"] == "mapped turn"
    # Run both packed policies, then connect every request to the actual
    # preceding reply. Field names on the two sides differ after filing.
    for side, plan in (("before", pack(a)), ("after", pack(b))):
        initial = deepcopy(row["saved"])
        if side == "after":
            for frame in [initial] + initial["stack"]:
                if frame["state"] == "Waiting":
                    assert frame["fields"].pop("round") == 1
                    frame["state"] = "Initial"
        requests = [s[side+"Request"] for s in steps]
        replies = run(plan, *requests)
        assert replies == [s[side+"Reply"] for s in steps]
        for x, prior, req in zip(steps, [initial] + replies[:-1], requests, strict=True):
            state = {k: prior[k] for k in ("state", "fields", "stack")}
            assert req == dict(state, ageMs=prior["ageMs"]+x["afterMs"], event=x["event"])
    return steps


def fixture():
    data = json.loads((folder/"call-gap.json").read_text())
    a, b = folder/"filing-1.fox", folder/"manual.fox"
    held = mapped(a, change, b, data, 1)
    assert [s["afterMs"] for s in held["witness"]["steps"]] == [0] + [1]*10
    for field in ("current", "reviewed"):
        data[field]["rows"][0]["saved"]["ageMs"] += 1
    short = mapped(a, change, b, data, 3)
    assert "witness" not in short and "replacement" not in short
    s = short["search"]
    assert s["noSchedule"] > 0 and s["clockUnknown"] == s["replayDeclined"] == 0
    del data["callGapMs"]
    default = mapped(a, change, b, data, 1)
    assert "callGapMs" not in default
    assert all(x["afterMs"] == 0 for x in default["witness"]["steps"])
    print("The last millisecond is usable. A missing schedule cannot be reported as a replay failure.")


def boundary(tmp):
    pair = policies(tmp)
    for count, gap in ((10, 1), (12, 5), (511, 1)):
        start = 300000-count*gap
        steps = review(pair, saved(count, start), gap, gap)
        assert [x["afterMs"] for x in steps] == [0] + [gap]*count
        assert steps[-1]["beforeRequest"]["ageMs"] == 300000
        assert steps[-1]["afterReply"]["reason"] == "Manual"
        review(pair, saved(count, start+1), gap, gap, 3)
    # Ten payments alone require nine gaps. Even the last payment
    # cannot occur on time with only eight milliseconds left.
    short = saved(10, 299992)
    review(pair, short, 1, 3, 3)
    assert len(review(pair, short, 0, 0)) == 11
    review(pair, saved(10, 300001), 0, 0, 3)
    review(pair, short, 10**60, 10**60, 3)
    print("Fixed gaps reach acceptance at the deadline in 11, 13 and 512 calls. One ms less fails.")


def change_rate(tmp):
    pair = policies(tmp, double=True)
    steps = review(pair, saved(67, 299953), 1, 1)
    assert len(steps) == 48
    assert [s["beforeRequest"]["fields"]["left"] for s in steps] == (
        list(range(7840, 7800, -2)) + list(range(7800, 7772, -1)))
    assert [s["afterMs"] for s in steps] == [0] + [1]*47
    review(pair, saved(67, 299954), 1, 1, 3)
    pair = policies(tmp, expiry=True, double=True)
    steps = review(pair, saved(67, 299954), 1, 1)
    assert steps[-1]["event"] == "wake" and steps[-1]["beforeRequest"]["ageMs"] == 300001
    steps = review(pair, saved(67, 299953), 1, 3)
    assert len(steps) == 48 and steps[-1]["event"] == "wake"
    assert 300001 <= steps[-1]["beforeRequest"]["ageMs"] <= 300003
    review(pair, saved(67, 299955), 1, 3, 3)
    print("Two rates share the gap at the switch. Acceptance and wake fall on opposite sides of expiry.")


def clocks(tmp):
    pair = policies(tmp, expiry=True)
    # No upper bound on the first arrival. Here it must wait 11 ms.
    steps = review(pair, saved(10, 299980), 1, 1)
    assert [s["afterMs"] for s in steps] == [11]+[1]*10
    assert steps[-1]["event"] == "wake"
    # Filing enters a new stage. Waiting longer before filing cannot
    # put the eighth subsequent delivery past a 10 ms deadline.
    pair = policies(tmp, expiry=True, deadline="10ms")
    fresh = case("A", "fresh")
    steps = review(pair, fresh, 1, 2)
    assert len(steps) == 9 and steps[0]["event"]["port"] == "Office.File"
    assert steps[-1]["event"] == "wake" and steps[0]["beforeReply"]["ageMs"] == 0
    assert all(s["beforeRequest"]["ageMs"] <= 10 for s in steps[1:-1])
    assert sum(s["afterMs"] for s in steps[1:]) == steps[-1]["beforeRequest"]["ageMs"] > 10
    review(pair, fresh, 1, 1, 3)
    pair = policies(tmp, reversible=True)
    row = case("A", "Waiting", 299987, round=1, left=3)
    row["saved"]["stack"] = [dict(state="Waiting", fields=dict(round=1, left=7785))]
    steps = review(pair, row, 1, 1)
    assert steps[0]["event"] == "undo" and steps[-1]["beforeRequest"]["ageMs"] == 300000
    assert [len(x["beforeReply"]["stack"]) for x in steps[1:-1]] == list(range(1, 13))
    row["saved"]["ageMs"] += 1
    review(pair, row, 1, 1, 3)
    print("Waiting before filing cannot extend a reset clock. Same-stage undo keeps the age.")


def protection(tmp):
    def small(src):
        return src.replace("10000", "10").replace("7773", "9")
    pair = write(tmp, small(before), small(manual))
    row = case("A", "Waiting", 299999, round=1, left=10)
    assert len(review(pair, row, 1, 1)) == 2
    review(pair, row, 2, 2, 3)
    a, b = folder/"filing-1.fox", folder/"filing-2.fox"
    data = population([saved(10, 299992), case("B", "Done")])
    checked = dict(data, callGapMs=dict(min=1, max=3))
    assert mapped(a, change, b, data)["replacement"] == mapped(a, change, b, checked)["replacement"]
    bad = [None, 1, {}, dict(min=2, max=1), dict(min=-1, max=1), dict(min=1, max="2"),
           dict(min=1, max=2, units="s"), dict(min=0), dict(min=1.5, max=2)]
    for value in bad:
        held = mapped(a, change, b, dict(data, callGapMs=value), 1)
        assert "witness" not in held and "search" not in held
    a, b = policies(tmp)
    stale = dict(checked, current=deepcopy(checked["current"]))
    stale["current"]["rows"][1]["saved"]["ageMs"] += 1
    for invalid in (stale, dict(checked, roster=["A"])):
        held = mapped(a, change, b, invalid, 1)
        assert "search" not in held and "witness" not in held
    export = tmp/"independent.json"
    export.write_text(json.dumps({k: data[k] for k in ("current", "roster")}))
    for payload, code in ((checked, 3), (stale, 1)):
        r = json.loads(call("migrate", "--json", "--review", "-", "--against", export,
                            "--map", change, a, b, rows=[payload], code=code))
        assert r["sourceCompared"] == (code == 3)
        assert not r["installed"] and "witness" not in r and "replacement" not in r
    print("Finite paths, input validation, independent sources and whole-roster gates passed.")


if __name__ == "__main__":
    fixture()
    with tempfile.TemporaryDirectory() as path:
        for test in (boundary, change_rate, clocks, protection):
            test(Path(path))
