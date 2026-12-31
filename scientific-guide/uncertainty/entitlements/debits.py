"""Vary the number of debits a credit must finance, including a late deficit."""
import json
from pathlib import Path
import sys
import tempfile

from cycles import call, root


def plan(directory, name, first, debit, count):
    # A missing count means customers can keep claiming without another deposit.
    destination = "Active(tier)" if count is None else f"Active(tier, left = {count})"
    active = "Active(tier: Tier)" if count is None else "Active(tier: Tier, left: Count)"
    source = "Active(tier)" if count is None else "Active(tier, left)"
    work = f"Ledger.Credit(tier, points = {debit})"
    required = work.replace("(tier,", "(tier = state.tier,")
    if count is None:
        rule = f"on Desk.Claim -> Active(tier) emit {work}"
        law = f"in Active on Desk.Claim must commit Active(tier = state.tier) requests exactly [{required}]"
    else:
        rule = f"""on Desk.Claim {{
      when left > 1 -> Active(tier, left = left - 1) emit {work}
      else -> Pending(tier) emit {work}
    }}"""
        law = f"""in Active on Desk.Claim when state.left > 1
  must commit Active(tier = state.tier, left = state.left - 1) requests exactly [{required}]
}}
contract Last {{
  in Active on Desk.Claim when state.left == 1
  must commit Pending(tier = state.tier) requests exactly [{required}]"""
    path = directory / (name + ".fox")
    path.write_text(f"""module Club.Rewards
key Member
type Tier = Int[1..3]
type Points = Int[0..1000000]
{"type Count = Int[1.." + str(count) + "]" if count else ""}
source Desk = Open(tier: Tier) | Validate | Claim
sink Ledger = Credit(tier: Tier, points: Points)
process Grant by Member {{
  state Pending(tier: Tier) | {active}
  start Desk.Open(tier) -> Pending(tier)
  in Pending(tier) {{
    on Desk.Validate -> {destination} emit Ledger.Credit(tier, points = {first})
  }}
  in {source} {{
    {rule}
  }}
  otherwise reject Unavailable
}}
contracts complete otherwise reject Unavailable
contract Begin {{
  in fresh on Desk.Open must commit Pending(tier = event.tier) requests exactly []
}}
contract Manual {{
  in Pending on Desk.Validate must commit {destination.replace("(tier", "(tier = state.tier")}
  requests exactly [Ledger.Credit(tier = state.tier, points = {first})]
}}
contract Debit {{
  {law}
}}
""")
    return path


def main(cli, tmp, baseline):
    data = json.loads((root / "holders.json").read_text())

    def check(count, deposit, cost, code):
        a = plan(tmp, "old", 50, 50, count)
        b = plan(tmp, "new", 50 + deposit, 50 - cost, count)
        result = json.loads(call(cli, "migrate", "--json", "--review", "-", "--entitlements",
                                 root / "running.fox", a, b, data=json.dumps(data)+"\n", code=code))
        assert not result["installed"] and ("replacement" in result) == (code == 0)
        assert result["status"] == {0: "eligible", 1: "retained", 3: "inconclusive"}[code]
        print(count, deposit, cost, result["status"], result.get("reason", result.get("checks", [None])[0]))
        if code == 0:
            assert result["replacement"] == dict(data["current"], edition=2)
            assert len(result["checks"]) == len(data["current"]["rows"])
            for proof in result["checks"]:
                assert proof["method"] == "running floor"
                assert proof["states"] == count + 1 and proof["transitions"] == 6 * (count + 1)
                assert proof["maxCreditBound"] == count * cost
        elif code == 1:
            w = result["witness"]
            if count is None:
                assert len(w["steps"]) == w["creditNumber"] == 1002
                assert (w["violation"]["before"], w["violation"]["after"]) == (50100, 50099)
                assert result["rootCaseId"] == "member-1"
            else:
                assert len(w["steps"]) == count + 1
            assert w["violation"]["after"] == w["violation"]["before"] - 1
        else:
            assert "witness" not in result and "512 saved states" in result["reason"]
        return a, b, result

    for n in (2, 8, 24):
        check(n, n*40 + 3, 40, 0)
        check(n, n*40 - 1, 40, 1)
    a, b, report = check(None, 1000, 1, 3 if baseline else 1)
    # Call 1002 is the first loss. Check every transition in the two
    # streams against independently constructed next requests.
    for side, src, expected in (("before", a, 50100), ("after", b, 50099)):
        path = src.with_suffix(".turn")
        path.write_text(call(cli, "pack", src))
        saved = data["current"]["rows"][0]["saved"]
        requests = [dict(saved, event="Desk.Validate")] + [
            dict(saved, state="Active", event="Desk.Claim", ageMs=0) for _ in range(1001)]
        results = list(map(json.loads, call(cli, "run", path,
                           data="".join(json.dumps(q)+"\n" for q in requests)).splitlines()))
        assert len(results) == len(requests)
        if not baseline:
            steps = report["witness"]["steps"]
            assert all(step["afterMs"] == 0 for step in steps)
            assert results == [step[side + "Reply"] for step in steps]
            for req, step in zip(requests, steps, strict=True):
                event = dict(port=req["event"], fields={})
                assert step["event"] == event and step[side + "Request"] == dict(req, event=event)
        for reply, nxt in zip(results, requests[1:]):
            assert all(reply[k] == nxt[k] for k in ("state", "fields", "ageMs", "stack"))
        assert all(r["decision"] == "commit" and len(r["requests"]) == 1 for r in results)
        amounts = [reply["requests"][0]["fields"]["points"] for reply in results]
        assert amounts == ([50] * 1002 if src == a else [1050] + [49] * 1001)
        assert sum(amounts) == expected
        assert sum(amounts[:-1]) == 50050
    print("Both packed policies confirm a one-point shortfall at credit 1002.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(sys.argv[1]).resolve(strict=True), Path(work), "--baseline" in sys.argv[2:])
