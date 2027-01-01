"""One expensive entrance can hide a shorter explanation through another route."""
import json
from pathlib import Path
import sys
import tempfile

from cycles import call, root


def plan(folder, old, shared, direct_first, cheap):
    path = folder / ("old.fox" if old else "new.fox")
    # Two distinct entrances can reach the same cycle or separate cycles.
    ports = "Direct | Refer" if direct_first else "Refer | Direct"
    target = "Active" if shared else "Alternate"
    fee = 50 if old else 49
    start = 50 if old else 5050
    second = 50 if old else 50 + cheap
    states = "" if shared else " | Alternate(tier: Tier)"
    extra = "" if shared else f"""  in Alternate(tier) {{
    on Desk.Claim -> Alternate(tier) emit Ledger.Credit(tier, points = {fee})
  }}
"""
    path.write_text(f"""module Club.Rewards
key Member
type Tier = Int[1..3]
type Points = Int[0..10000]
source Desk = Open(tier: Tier) | {ports} | Start | Claim
sink Ledger = Credit(tier: Tier, points: Points)
process Grant by Member {{
  state Pending(tier: Tier) | Routed(tier: Tier) | Active(tier: Tier){states}
  start Desk.Open(tier) -> Pending(tier)
  in Pending(tier) {{
    on Desk.Direct -> Active(tier) emit Ledger.Credit(tier, points = {start})
    on Desk.Refer -> Routed(tier)
  }}
  in Routed(tier) {{
    on Desk.Start -> {target}(tier) emit Ledger.Credit(tier, points = {second})
  }}
  in Active(tier) {{
    on Desk.Claim -> Active(tier) emit Ledger.Credit(tier, points = {fee})
  }}
{extra}  otherwise reject Unavailable
}}
contracts complete otherwise reject Unavailable
contract Begin {{
  in fresh on Desk.Open must commit Pending(tier = event.tier) requests exactly []
}}
contract Direct {{
  in Pending on Desk.Direct must commit Active(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {start})]
}}
contract Refer {{
  in Pending on Desk.Refer must commit Routed(tier = state.tier) requests exactly []
}}
contract Enter {{
  in Routed on Desk.Start must commit {target}(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {second})]
}}
contract Debit {{
  in Active on Desk.Claim must commit Active(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {fee})]
}}
""")
    if not shared:
        with path.open("a") as out:
            out.write(f"""contract AlternateDebit {{
  in Alternate on Desk.Claim must commit Alternate(tier = state.tier)
  requests exactly [Ledger.Credit(tier = state.tier, points = {fee})]
}}
""")
    return path


def replay(cli, src, label, shared, steps, initial, n):
    packed = src.with_suffix(".turn")
    packed.write_text(call(cli, "pack", src))
    active = "Active" if shared else "Alternate"
    inputs = [dict(initial, event="Desk.Refer"),
              dict(initial, state="Routed", ageMs=0, event="Desk.Start")]
    inputs += [dict(initial, state=active, ageMs=0, event="Desk.Claim") for _ in range(n+1)]
    replies = list(map(json.loads, call(cli, "run", packed,
                       data="".join(json.dumps(q)+"\n" for q in inputs)).splitlines()))
    for step, req, reply in zip(steps, inputs, replies, strict=True):
        event = dict(port=req["event"], fields={})
        assert step[label + "Request"] == dict(req, event=event)
        assert step[label + "Reply"] == reply and step["afterMs"] == 0
    return [w["fields"]["points"] for reply in replies for w in reply["requests"]]


def main(cli, tmp, baseline):
    data = json.loads((root / "holders.json").read_text())
    for shared in (True, False):
        for direct_first in (True, False):
            n = 600
            a, b = [plan(tmp, old, shared, direct_first, n) for old in (True, False)]
            raw = call(cli, "migrate", "--json", "--review", "-", "--entitlements",
                       root / "running.fox", a, b, data=json.dumps(data)+"\n",
                       code=3 if baseline else 1)
            r = json.loads(raw)
            print("shared" if shared else "separate", "direct first" if direct_first else "refer first",
                  r["status"], len(r.get("witness", {}).get("steps", [])),
                  "bytes", len(raw.encode()), "visits",
                  r.get("witness", {}).get("pathSearch", {}).get("edgeVisits"))
            assert not r["installed"] and "replacement" not in r and not r["diagnostics"]
            if baseline:
                assert r["status"] == "inconclusive" and "witness" not in r
                continue
            assert r["status"] == "retained" and r["rootCaseId"] == "member-1"
            w = r["witness"]
            s = w["pathSearch"]
            assert not s["cycleFallback"] and s["maxCalls"] == 4096
            assert 0 < s["edgeVisits"] <= s["maxEdgeVisits"] == 262144
            assert w["creditNumber"] == n+2 and len(w["steps"]) == n+3
            initial = data["current"]["rows"][0]["saved"]
            old = replay(cli, a, "before", shared, w["steps"], initial, n)
            new = replay(cli, b, "after", shared, w["steps"], initial, n)
            assert old == [50]*(n+2) and new == [50+n] + [49]*(n+1)
            assert sum(old) == w["violation"]["before"] == sum(new)+1
            assert sum(new) == w["violation"]["after"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(sys.argv[1]).resolve(strict=True), Path(work), "--baseline" in sys.argv[2:])
