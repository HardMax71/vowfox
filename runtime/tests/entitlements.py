"""An owner's independent promise can reject two identical editions."""
from copy import deepcopy
from itertools import permutations
import json
from pathlib import Path
import shutil
import tempfile

from checkpoints import call, run

root = Path("scientific-guide/uncertainty/entitlements")
old, approved, loss, promise = (root / f"{n}.fox" for n in ("before", "approved", "loss", "promise"))
holders = json.loads((root / "holders.json").read_text())


def review(new, code, snapshot=holders, rule=promise, before=old):
    args = [] if rule is None else ["--entitlements", rule]
    out = json.loads(call("migrate", "--json", "--review", "-", *args, before, new,
                          rows=[snapshot], code=code))
    assert out["status"] == {0: "eligible", 1: "retained", 3: "inconclusive"}[code], out
    assert out["installed"] is out["certified"] is out["contractsCompared"] is False
    assert ("replacement" in out) == (code == 0), out
    if code == 0:
        assert out["replacement"] == dict(snapshot["current"], edition=snapshot["targetEdition"])
    return out


def replay(tmp, witness, before, after):
    steps = witness["steps"]
    for side, source in [("before", before), ("after", after)]:
        plan = tmp / f"{side}.turn"
        plan.write_text(call("pack", source))
        actual = run(plan, *(s[side + "Request"] for s in steps))
        assert actual == [s[side + "Reply"] for s in steps]
        for prior, step in zip(actual, steps[1:]):
            req = step[side + "Request"]
            assert req["ageMs"] == prior["ageMs"] + step["afterMs"]
            for field in ("state", "fields", "stack"):
                assert req[field] == prior[field]


def outcomes(tmp):
    review(approved, 1, rule=None)
    review(old, 0, rule=None)
    unchanged = review(old, 1)
    assert unchanged["witness"]["violation"]["after"] == 10
    ok = review(approved, 0)
    assert ok["entitlements"]["clauses"][0]["name"] == "Bonus"
    # The same two editions pass or fail solely on the owner's obligation.
    tighter = tmp / "tighter.fox"
    tighter.write_text(promise.read_text().replace("prior + 2", "prior + 1"))
    assert review(approved, 1, rule=tighter)["witness"]["violation"]["after"] == 12
    for order in permutations(holders["current"]["rows"]):
        raw = dict(holders, current=dict(holders["current"], rows=order))
        out = review(loss, 1, raw)
        assert out["rootCaseId"] == "member-3"
    for row in holders["current"]["rows"]:
        batch = dict(edition=1, rows=[row])
        raw = dict(holders, roster=[row["caseId"]], current=batch, reviewed=batch)
        review(loss, 1 if row["caseId"] == "member-3" else 0, raw)
    w = review(loss, 1)["witness"]
    replay(tmp, w, old, loss)
    late, = w["steps"]
    assert late["event"]["port"] == "Desk.Claim" and late["beforeRequest"]["ageMs"] == 1800001
    valid, invalid = late["comparisons"]
    assert valid["satisfied"] and valid["answerIndex"] == 0
    assert invalid == w["violation"] and not invalid["satisfied"] and invalid["answerIndex"] == 1
    # Without automatic validation the same breach needs two wire calls.
    manual = []
    for source in (old, loss):
        path = tmp / source.name
        text = source.read_text()
        text = text[:text.index("contract Automatic")] + text[text.index("contract Collect"):]
        path.write_text("\n".join(line for line in text.splitlines() if "after 30min" not in line))
        manual.append(path)
    w = review(manual[1], 1, before=manual[0])["witness"]
    replay(tmp, w, *manual)
    first, last = w["steps"]
    assert first["beforeReply"] != first["afterReply"] and first["comparisons"][0]["satisfied"]
    assert last["beforeReply"] == last["afterReply"]
    assert w["violation"] == dict(contract="Bonus", port="Ledger.Credit", field="points",
                                   before=10, after=10, answerIndex=0, workIndex=0, satisfied=False)
    print("Approved three bonuses. One missing bonus blocks all six row orders. Replayed both plans.")


def adversarial(tmp):
    for change in (lambda r: r["rows"].pop(), lambda r: r["rows"].append(r["rows"][0]),
                   lambda r: r["rows"][2].update(revision=3), lambda r: r.update(edition=3),
                   lambda r: r["rows"][0]["saved"].update(ageMs=999)):
        raw = deepcopy(holders)
        change(raw["current"])
        review(approved, 1, raw)
    text = promise.read_text()
    condition = text.split("ensuring ")[1].splitlines()[0]
    bad = tmp / "wrong.fox"
    for key, value in [("Rewards", "Other"), ("Grant", "Other"), ("1 -> 2", "2 -> 3"),
                       ("Credit", "Missing"), ("points as", "missing as"), ("next.points", "next.tier"),
                       (condition, "true"), (condition, "next.points == next.points and prior == prior"),
                       (condition, "next.points >= 0 and prior > 0"), (condition, "next.points > prior + 100"),
                       (condition, "next.points < prior and next.points > prior")]:
        bad.write_text(text.replace(key, value))
        review(approved, 1, rule=bad)
    clause = text[text.index("  contract"):text.rindex("}")]
    for name in ("Bonus", "New"):
        bad.write_text(text[:text.rindex("}")] + clause.replace("Bonus", name) + "}")
        assert "duplicate" in review(approved, 1, rule=bad)["reason"]
    call("migrate", old, promise, old, code=1)
    raw = deepcopy(holders)
    for side in ("current", "reviewed"):
        for row in raw[side]["rows"]:
            row["saved"].update(state="Done", fields={})
    assert review(approved, 3, raw)["unexercised"] == ["Bonus"]
    # Exhaustive analysis unavailable even though exact model equality holds.
    big = tmp / "wide.fox"
    big.write_text(old.read_text().replace("1..3", "1..9999"))
    review(big, 3, before=big)
    flow = tmp / "tied/flow.fox"
    shutil.copytree("runtime/tests/tied", flow.parent)
    shutil.copyfile("docs/examples/handoff.fox", flow.parent / "handoff.fox")
    review(flow, 3, before=flow)
    journal = tmp / "journal.fox"
    journal.write_text(Path("docs/examples/printing.fox").read_text().replace(
        "process PrintRun", "sink Ledger = Credit(points: Copies)\nprocess PrintRun"))
    bad.write_text(text.replace("Club.Rewards process Grant", "Print.Orders process PrintRun"))
    review(journal, 3, rule=bad, before=journal)
    enum = tmp / "enum.fox"
    enum.write_text(old.read_text().replace("Int[1..3]", "Bronze | Silver | Gold"))
    bad.write_text(text.replace("points", "tier"))
    assert "declared Int" in review(enum, 1, rule=bad, before=enum)["reason"]
    print("Staleness, vacuity, scope errors, duplicate rules and unsupported inputs withheld.")


def protections(tmp):
    new = tmp / "proposal.fox"
    for edit, contract in [
        ("emit Ledger.Credit(tier = 1, points = 12) emit Ledger.Stamp",
         "Ledger.Credit(tier = 1, points = 12), Ledger.Stamp"),
        ("emit Ledger.Stamp emit Ledger.Credit(tier, points = 12)",
         "Ledger.Stamp, Ledger.Credit(tier = state.tier, points = 12)"),
        ("emit Ledger.Credit(tier, points = 12)", "Ledger.Credit(tier = state.tier, points = 12)"),
        ("emit Ledger.Credit(tier, points = 12) emit Ledger.Stamp emit Ledger.Stamp",
         "Ledger.Credit(tier = state.tier, points = 12), Ledger.Stamp, Ledger.Stamp")]:
        text = approved.read_text().replace("emit Ledger.Credit(tier, points = 12) emit Ledger.Stamp", edit)
        new.write_text(text.replace("Ledger.Credit(tier = state.tier, points = 12), Ledger.Stamp", contract))
        assert review(new, 1)["witness"]["violation"]["kind"] == "protected observation"
    new.write_text(approved.read_text().replace("Unavailable", "NotAllowed"))
    review(new, 1)
    new.write_text(approved.read_text().replace("30min", "5min"))
    review(new, 3)
    new.write_text(approved.read_text().replace("Validate -> Active(tier)", "Validate -> Active(tier = 1)")
                   .replace("Validate must commit Active(tier = state.tier)", "Validate must commit Active(tier = 1)"))
    review(new, 1)
    print("Other fields, states, ordered work, multiplicity, refusal reasons and deadlines remain protected.")


def coverage(tmp):
    a, b = tmp / "old.fox", tmp / "new.fox"
    for path, source in ((a, old), (b, approved)):
        text = source.read_text()
        text = text[:text.index("    after 30min")] + "    after 30min -> Done\n" + text[text.index("  }"):]
        text = text[:text.index("  in Pending after")] + (
            "  in Pending after 30min must commit Done requests exactly []\n}\n" + text[text.index("contract Collect"):])
        path.write_text(text)
    raw = deepcopy(holders)
    for side in ("current", "reviewed"):
        for row in raw[side]["rows"]:
            row["saved"]["ageMs"] = 1800001
    assert review(b, 3, raw, before=a)["unexercised"] == ["Bonus"]
    for side in ("current", "reviewed"):
        raw[side]["rows"][1]["saved"]["ageMs"] = 1800000
    review(b, 0, raw, before=a)
    # A second promise covers a different work item and may favour a decrease.
    for path, source, fee in ((a, old, 5), (b, approved, 4)):
        text = source.read_text().replace("| Stamp", "| Stamp(fee: Points)")
        path.write_text(text.replace("Ledger.Stamp", f"Ledger.Stamp(fee = {fee})"))
    second = tmp / "both.fox"
    second.write_text(promise.read_text().rstrip()[:-1] +
                      "  contract Discount { sink Ledger.Stamp(fee as cost) ensuring next.fee < cost }\n}")
    review(b, 1, before=a)
    review(b, 0, before=a, rule=second)
    second.write_text(second.read_text().replace("< cost", "> cost"))
    assert review(b, 1, before=a, rule=second)["witness"]["violation"]["contract"] == "Discount"
    print("Every promise has a live application. The last on-time millisecond and lower fees are covered.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as path:
        for test in (outcomes, adversarial, protections, coverage):
            test(Path(path))
