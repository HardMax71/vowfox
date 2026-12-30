"""Full replay, cold restart and checked-source comparisons for linked flows."""
import json
from pathlib import Path
import shutil
import tempfile

from checkpoints import call, run

examples = Path("docs/examples")
scope = dict(populationId="roster-a", edition="2026.1")


def event(port, case=1, ms=0, **fields):
    value = dict(port=port, fields=fields) if fields else port
    return dict(case=case, afterMs=ms, event=value)


def compare(tmp, source, size, steps):
    """Restart at each cut. Check both the old prefix and an independent import."""
    file = examples / source
    plan = tmp / (file.stem + ".turn")
    plan.write_text(call("pack", file))
    history, saved = [], dict(history=[])
    requests, replies = [], []
    for row, expected in steps:
        plain = dict(cases=size, history=history, **row)
        resume = dict(cases=size, scope=scope, **saved, **row)
        full, actual, imported = run(plan, plain, resume, dict(plain, scope=scope),
                                     code=int(expected == "error"))
        assert actual == imported, (row, actual, imported)
        if expected == "error":
            assert actual == full and set(full) == {"error"}, (row, full, actual)
            continue
        requests.append(resume)
        replies.append(actual.copy())
        history = full.pop("history")
        token = actual.pop("checkpoint")
        assert actual == full and actual["decision"] == expected, (row, full, actual)
        assert token["format"] == "vowfox.flow/1" and token["cases"] == size
        if expected == "blocked":
            assert not actual["requests"]
            if "checkpoint" in saved:
                assert token == saved["checkpoint"]
        saved = dict(checkpoint=token)
    batch = call("decide", file, "--batch", "--input", "-", rows=requests)
    for i, (line, reply) in enumerate(zip(batch.splitlines(), replies, strict=True), 1):
        assert json.loads(line) == dict(reply, command="decide", diagnostics=[], exitCode=0,
                                        file=str(file), inputLine=i, status="ok")
    print(f"{source}: {len(steps)} turns agree across replay, import and cold restart")
    return plan, replies


def capacity(tmp):
    key = "P_1.-@" + "A" * 140
    a = event("Sale.Store.Purchase", parcel=key)
    b = event("Sale.Store.Purchase", case=2, parcel="B")
    packed = event("Pack.Warehouse.Packed", parcel=key)
    plan, replies = compare(tmp, "dispatch/flow.fox", 2, [
        (event("Pack.Warehouse.Packed", parcel="no"), "blocked"),
        (a, "commit"), (b, "blocked"), (event("Pack.Warehouse.Packed", parcel="B"), "blocked"),
        (packed, "commit"), (b, "commit"), (event("Pack.Warehouse.Packed", case=2, parcel="B"), "commit"),
    ])
    assert replies[2]["records"]["Pack"]["state"] == "fresh" and replies[-1]["finished"]
    assert replies[4]["requests"] == [dict(port="Pack.Transport.Collect", fields=dict(parcel=key))]
    # Same case 2 is fresh in both. The unseen case 1 changes the decision.
    assert replies[2]["decision"] == "blocked" and replies[5]["decision"] == "commit"
    cp = replies[1]["checkpoint"]
    valid = dict(scope=scope, cases=2, checkpoint=cp, **b)
    bad = [dict(valid, history=[]), dict(valid, cases=1), dict(valid, case=3),
           dict(cases=2, checkpoint=cp, **b), dict(cases=2, scope=scope, **b),
           dict(cases=2, scope=scope, history=[a, b], **packed)]
    for owner in [None, dict(caseId="A", edition="1"), dict(scope, populationId=" "),
                  dict(scope, edition=""), dict(scope, edition="2"), dict(scope, populationId="roster-b")]:
        bad.append(dict(valid, scope=owner))
    for value in [None, {}, dict(cp, extra=1), dict(cp, format="vowfox.journal/1"),
                  dict(cp, cases=1), dict(cp, data="[]"), dict(cp, check="0"), dict(cp, source="0")]:
        bad.append(dict(valid, checkpoint=value))
    *errors, good = run(plan, *bad, valid, code=1)
    assert all(set(r) == {"error"} for r in errors) and good == replies[2]
    # Even an edit confined to a transitive import changes the plan.
    other = tmp / "dispatch"
    shutil.copytree(examples / "dispatch", other)
    with (other / "types.fox").open("a") as f:
        f.write("\n")
    altered = tmp / "altered.turn"
    altered.write_text(call("pack", other / "flow.fox"))
    assert "dependencies" in run(altered, valid, code=1)[0]["error"]
    panel = [dict(request=valid)]
    report = call("ask", "--json", "--input", "-", examples / "dispatch/flow.fox",
                  other / "flow.fox", rows=panel, code=1)
    assert "without scope or checkpoint" in report
    print("Roster, cardinality, import provenance, malformed input and comparison checks passed")


def clocks(tmp):
    a = event("Cart.Shop.Hold", session="A", amount="42.00")
    b = event("Second.Shop.Hold", session="B", amount="42.00")
    wake = event("Cart.wake", ms=1800001)
    _, replies = compare(tmp, "advanced/paired-checkout.fox", 1, [
        (a, "commit"), (b, "commit"), (event("Cart.wake", ms=1800000), "error"),
        (event("Second.wake", ms=1800001), "error"), (wake, "commit"),
        (event("Second.wake", ms=1), "error"), (a, "error"), (event("Second.wake"), "commit"),
    ])
    assert replies[2]["pendingWake"] == event("Second.wake")
    assert replies[2]["records"]["Second"]["wakeInMs"] == 0
    assert replies[3]["pendingWake"] is None
    for reply, name, key in zip(replies[2:], ["Cart", "Second"], ["A", "B"], strict=True):
        assert reply["requests"] == [dict(port=f"{name}.Stock.Release", fields=dict(session=key))]
    # The same two tags can hide different clock origins. The first wake
    # here leaves the other clock on its boundary, with one millisecond left.
    _, staggered = compare(tmp, "advanced/paired-checkout.fox", 1, [
        (a, "commit"), (dict(b, afterMs=1), "commit"),
        (event("Cart.wake", ms=1800000), "commit"), (event("Second.wake"), "error"),
        (event("Second.wake", ms=1), "commit"),
    ])
    assert staggered[1]["states"] == replies[1]["states"]
    assert staggered[2]["pendingWake"] is None
    assert staggered[2]["records"]["Second"]["wakeInMs"] == 1

    # A finite search representative or a round trip through a double
    # would lose the concrete age of the participant still awaiting a wake.
    elapsed = 10**24 + 1
    _, late = compare(tmp, "advanced/paired-checkout.fox", 1, [
        (a, "commit"), (b, "commit"), (event("Cart.wake", ms=elapsed), "commit"),
        (event("Second.wake"), "commit"),
    ])
    assert late[2]["records"]["Second"]["ageMs"] == elapsed
    assert late[2]["pendingWake"] == event("Second.wake")


def corrections(tmp):
    reserve = event("Plan.Owner.Reserve", units=2)
    undo = event("Plan.undo")
    _, rs = compare(tmp, "reservations.fox", 1, [
        (event("Plan.Owner.Open", limit=4), "commit"), (reserve, "commit"), (reserve, "commit"),
        (reserve, "blocked"), (undo, "commit"), (undo, "commit"), (undo, "error"),
        (reserve, "commit"), (event("Plan.Owner.Publish"), "commit"),
    ])
    assert rs[2]["records"]["Plan"]["stack"][0]["fields"]["used"] == 2
    assert rs[0]["checkpoint"] == rs[5]["checkpoint"]
    assert rs[-1]["records"]["Plan"]["stack"] == [] and rs[-1]["finished"]
    count = event("Run.Press.Count", job="J", left=2)
    _, rs = compare(tmp, "recount.fox", 1, [
        (event("Run.Desk.Start", job="J", total=4), "commit"), (count, "commit"),
        (event("Run.correct", receipt=1, amount=1), "commit"), (count, "commit"),
        (event("Run.reverse", receipt=2, amount=0), "commit"),
        (event("Run.reverse", receipt=2, amount=0), "error"),
        (event("Run.Press.Complete", job="J", left=3), "commit"),
    ])
    assert [r["records"]["Run"]["credits"] for r in rs] == [[], [2], [1], [1, 1], [1], [1]]
    assert rs[-1]["finished"]


def key_in_stack(tmp):
    # After Change, the first identity exists only in an undo frame. When
    # published, both identities disappear and only the new work names one.
    card = Path(__file__).resolve().parent / "contact/flow.fox"
    original = "old-@_." + "x" * 80
    start = event("Card.Desk.Start", contact=original)
    edit = event("Card.Desk.Change", contact="replacement")
    publish = event("Card.Desk.Publish")
    _, restored = compare(tmp, card, 1, [
        (start, "commit"), (edit, "commit"), (event("Card.undo"), "commit"), (publish, "commit"),
    ])
    _, changed = compare(tmp, card, 1, [(start, "commit"), (edit, "commit"), (publish, "commit")])
    assert restored[1]["records"]["Card"]["stack"][0]["fields"]["contact"] == original
    assert restored[-1]["requests"] == [dict(port="Card.Queue.Send", fields=dict(contact=original))]
    assert changed[-1]["requests"] == [dict(port="Card.Queue.Send", fields=dict(contact="replacement"))]
    assert restored[-1]["checkpoint"] == changed[-1]["checkpoint"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        capacity(tmp)
        clocks(tmp)
        corrections(tmp)
        key_in_stack(tmp)
