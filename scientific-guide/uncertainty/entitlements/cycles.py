"""Running-floor experiment. No state is installed and no result is used for approval."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent


def call(cli, *args, data="", code=0):
    p = subprocess.run([cli, *args], input=data, text=True, capture_output=True, timeout=180)
    assert p.returncode == code, (args, p.returncode, p.stdout[:500], p.stderr[:300])
    return p.stdout


def make(directory, first, last):
    text = (root / "rebalanced.fox").read_text()
    path = directory / f"cycle-{first}-{last}.fox"
    path.write_text(text.replace(" | Done", "")
                    .replace(" -> Done emit", " -> Pending(tier) emit")
                    .replace("must commit Done", "must commit Pending(tier = state.tier)")
                    .replace("points = 9)", f"points = {first})")
                    .replace("points = 13)", f"points = {last})"))
    return path


def calls(cli, plan, roster):
    packed = plan.with_suffix(".turn")
    packed.write_text(call(cli, "pack", plan))
    requests = [dict(row["saved"], state=state, ageMs=age, event=event)
                for row in roster["current"]["rows"]
                for state in ("Pending", "Active")
                for age in (0, 1800000, 1800001)
                for event in ("Desk.Validate", "Desk.Claim", "wake")]
    stream = "".join(json.dumps(x) + "\n" for x in requests)
    replies = list(map(json.loads, call(cli, "run", packed, data=stream).splitlines()))
    return list(zip(requests, replies, strict=True))


def compare(before, after, first):
    # Check every position, including expiry followed by a claim in a single turn.
    for (req, original), (req2, candidate) in zip(before, after, strict=True):
        assert req == req2
        expected = deepcopy(original)
        amounts = []
        for answer in expected["answers"]:
            for item in answer.get("requests", []):
                if item["port"] == "Ledger.Credit":
                    assert item["fields"] == dict(points=50, tier=req["fields"]["tier"])
                    amount = first if answer["state"] == "Active" else 10
                    amounts.append(amount)
                    item["fields"]["points"] = amount
        expected["requests"] = [q for ans in expected["answers"] for q in ans.get("requests", [])]
        assert expected == candidate
        if req["state"] == "Pending" and req["ageMs"] == 1800001 and req["event"] == "Desk.Claim":
            assert amounts == [first, 10]


def main(cli, tmp, baseline=False):
    roster = json.loads((root / "holders.json").read_text())
    base = make(tmp, 50, 50)
    original = calls(cli, base, roster)

    def review(plan, data, code):
        result = json.loads(call(cli, "migrate", "--json", "--review", "-", "--entitlements",
                                 root / "running.fox", base, plan, data=json.dumps(data)+"\n", code=code))
        assert not result["installed"] and not result["certified"]
        assert ("replacement" in result) == (code == 0)
        if code == 0:
            assert result["status"] == "eligible"
            assert result["replacement"] == dict(data["current"], edition=data["targetEdition"])
            assert len(result["checks"]) == 3
            for check in result["checks"]:
                assert check["method"] == "running floor" and check["maxCreditBound"] == 40
                assert check["states"] == 2 and check["transitions"] == 18
        elif code == 3:
            assert result["status"] == "inconclusive"
            assert "witness" not in result and "512 saved states" in result["reason"]
        else:
            assert result["status"] == "retained" and result["rootCaseId"] == "member-1"
        return result

    for first in (89, 90, 92):
        plan = make(tmp, first, 10)
        compare(original, calls(cli, plan, roster), first)
        result = review(plan, roster, 1 if first < 90 else (3 if baseline else 0))
        if first < 90:
            loss = result["witness"]["violation"]
            assert (loss["before"], loss["after"]) == (100, 99)
        print(first, "then 10 against 50 twice", result["status"], result.get("reason", "whole replacement"))

    mixed = deepcopy(roster)
    for name in ("reviewed", "current"):
        mixed[name]["rows"][0]["saved"].update(state="Active", ageMs=0)
    loss = review(plan, mixed, 1)["witness"]["violation"]
    assert (loss["before"], loss["after"]) == (50, 10)
    if not baseline:
        # A survivor in the wrong stage still blocks the entire proposal
        # when both other cases have already passed.
        mixed["current"]["rows"].reverse()
        loss = review(plan, mixed, 1)["witness"]["violation"]
        assert (loss["before"], loss["after"]) == (50, 10)
        late = deepcopy(roster)
        for key in ("reviewed", "current"):
            late[key]["rows"][1]["saved"]["ageMs"] = 1800001
        review(plan, late, 0)
    print("A different saved stage exposes a loss on the first credit.")
    print(4 * len(original), "packed replies checked across stages, tiers, inputs and ages.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(sys.argv[1]).resolve(strict=True), Path(work), "--baseline" in sys.argv[2:])
