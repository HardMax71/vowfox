"""A deadline at the cut and an expiry that can lose money before the claim restores it."""
from pathlib import Path
import json
import sys
from copy import deepcopy
import tempfile

from cycles import call, root
from debits import plan


def timed(folder, label, deposit, fee, rebate):
    path = folder / (label + ".fox")
    path.write_text(f"""module Club.Rewards
key Member
type Tier = Int[1..3]
type Points = Int[0..1000000]
source Desk = Open(tier: Tier) | Validate | Claim
sink Ledger = Credit(tier: Tier, points: Points)
process Grant by Member {{
  state Pending(tier: Tier) | Active(tier: Tier) | Due(tier: Tier) | Closed
  start Desk.Open(tier) -> Pending(tier)
  in Pending(tier) {{
    on Desk.Validate -> Active(tier) emit Ledger.Credit(tier, points = {deposit})
    after 1s -> Closed
  }}
  in Active(tier) {{
    after 10ms -> Due(tier) emit Ledger.Credit(tier, points = {fee})
  }}
  in Due(tier) {{
    on Desk.Claim -> Active(tier) emit Ledger.Credit(tier, points = {rebate})
  }}
  otherwise reject Unavailable
}}
contracts complete otherwise reject Unavailable
contract Begin {{
  in fresh on Desk.Open must commit Pending(tier = event.tier) requests exactly []
}}
contract Manual {{
  in Pending on Desk.Validate must commit Active(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {deposit})]
}}
contract Cancel {{
  in Pending after 1s must commit Closed requests exactly []
}}
contract Debit {{
  in Active after 10ms must commit Due(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {fee})]
}}
contract Rebate {{
  in Due on Desk.Claim must commit Active(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {rebate})]
}}
""")
    return path


def check(cli, data, a, b, code):
    r = json.loads(call(cli, "migrate", "--json", "--review", "-", "--entitlements",
                        root / "running.fox", a, b, data=json.dumps(data)+"\n", code=code))
    assert not r["installed"] and not r["certified"] and "replacement" not in r
    if code == 3:
        assert r["status"] == "inconclusive" and "witness" not in r
    else:
        assert r["status"] == "retained"
    return r


def replay(cli, src, age, steps, side):
    # Rebuild the clock and each request without copying any saved
    # state from the witness. The two replies share the same next frame.
    packed = src.with_suffix(".turn")
    packed.write_text(call(cli, "pack", src))
    requests = [dict(state="Pending", fields=dict(tier=1), ageMs=age, stack=[], event="Desk.Validate")]
    requests += [dict(state="Active", fields=dict(tier=1), ageMs=11, stack=[], event="Desk.Claim")
                 for _ in range(599)]
    replies = list(map(json.loads, call(cli, "run", packed,
                       data="".join(json.dumps(q)+"\n" for q in requests)).splitlines()))
    for i, (q, reply, step) in enumerate(zip(requests, replies, steps, strict=True)):
        event = dict(port=q["event"], fields={})
        assert step["event"] == event and step["afterMs"] == (11 if i else 0)
        assert step[side + "Request"] == dict(q, event=event)
        assert step[side + "Reply"] == reply
        assert (reply["state"], reply["fields"], reply["stack"]) == ("Active", dict(tier=1), [])
        assert reply["ageMs"] == 0 and reply["wakeInMs"] == 11
    return [w["fields"]["points"] for reply in replies for w in reply["requests"]]


def alternatives(folder, fast_first):
    # Both claims reach the same saved frame and age. With 5,000 spare
    # points the one-point debit misses the limit. The three-point one fits.
    plans = []
    for name, first, slow, fast in (("old", 50, 50, 50), ("new", 5050, 49, 47)):
        path = plan(folder, name, first, slow, None)
        ports = "Fast | Claim" if fast_first else "Claim | Fast"
        text = path.read_text().replace("Validate | Claim", "Validate | " + ports)
        line = f"    on Desk.Fast -> Active(tier) emit Ledger.Credit(tier, points = {fast})"
        text = text.replace("    on Desk.Claim", line + "\n    on Desk.Claim")
        path.write_text(text + f"""contract Fast {{
  in Active on Desk.Fast must commit Active(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {fast})]
}}
""")
        plans.append(path)
    return plans


def main(cli, tmp, baseline):
    a = timed(tmp, "old", 50, 50, 50)
    b = timed(tmp, "new", 650, 47, 52)
    data = json.loads((root / "holders.json").read_text())
    # Member 1 can validate at exactly 1,000 ms. The two others are too late.
    live = check(cli, data, a, b, 3 if baseline else 1)
    if not baseline:
        assert live["rootCaseId"] == "member-1"
        w = live["witness"]
        assert len(w["steps"]) == 600 and w["creditNumber"] == 1198
        old, new = (replay(cli, src, 1000, w["steps"], name)
                    for name, src in (("before", a), ("after", b)))
        assert old == [50] * 1199 and new == [650] + [47, 52] * 599
        comparisons = [c for step in w["steps"] for c in step["comparisons"]]
        before = after = 0
        for i, (x, y, c) in enumerate(zip(old, new, comparisons, strict=True), 1):
            before += x
            after += y
            assert (c["before"], c["after"]) == (before, after)
            assert c["satisfied"] == (after >= before) == (i != 1198)
        assert comparisons[-2] == w["violation"] and w["violation"]["answerIndex"] == 0
        assert (before, after) == (59950, 59951)
        print("At the deadline, credit 1198 loses one point. Credit 1199 restores the floor.")

    expired = deepcopy(data)
    for version in ("reviewed", "current"):
        expired[version]["rows"][0]["saved"]["ageMs"] = 1001
    check(cli, expired, a, b, 3)
    print("One millisecond later the losing cycle is unreachable. No witness returned.")

    stale = deepcopy(data)
    stale["current"]["rows"][-1]["saved"]["ageMs"] += 1
    held = check(cli, stale, a, b, 1)
    assert "stale" in held["reason"] and "witness" not in held

    # An additional unit would require one more call than the expansion budget.
    a = plan(tmp, "base", 50, 50, None)
    for deposit in (4094, 4095, 999950):
        b = plan(tmp, "candidate", 50 + deposit, 49, None)
        fits = deposit == 4094 and not baseline
        result = check(cli, data, a, b, 1 if fits else 3)
        if fits:
            w = result["witness"]
            assert len(w["steps"]) == w["creditNumber"] == 4096
            assert w["violation"]["after"] == w["violation"]["before"] - 1
        print("First loss at call", deposit+2, result["status"])

    for fast_first in (True, False):
        a, b = alternatives(tmp, fast_first)
        result = check(cli, data, a, b, 3 if baseline else 1)
        if not baseline:
            w = result["witness"]
            assert len(w["steps"]) == w["creditNumber"] == 1668
            assert all(s["event"]["port"] == "Desk.Fast" for s in w["steps"][1:])
            assert (w["violation"]["before"], w["violation"]["after"]) == (83400, 83399)
        print("Fast claim first" if fast_first else "Slow claim first", result["status"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(sys.argv[1]).resolve(strict=True), Path(work), "--baseline" in sys.argv[2:])
