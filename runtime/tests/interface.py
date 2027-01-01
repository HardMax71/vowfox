"""Exercise the published vocabulary against the real worker, including linked ports."""
import json
from pathlib import Path
import tempfile

from checkpoints import call, run, start

examples = Path("docs/examples")


def describe(tmp, name, protocol="ordinary"):
    source = examples / (name + ".fox")
    bundle = tmp / (source.stem + ".turn")
    bundle.write_text(call("pack", source))
    info = json.loads(call("describe", bundle))
    assert info["protocol"] == protocol
    assert "version" not in info
    assert info["sourceCertified"] is False
    assert "source" not in info and "dependencies" not in info
    return bundle, info


def labelled(tmp):
    # A policy label is optional and belongs to the source alone.
    for name in ("deadline", "printing", "recount"):
        src = tmp / f"{name}.fox"
        text = (examples / src.name).read_text()
        head, rest = text.split("\n", 1)
        if name == "recount":
            head = head.replace(" {", " version 7 {")
        else:
            head += "\nversion 7"
        src.write_text(head + "\n" + rest)
        plan = tmp / f"{name}.turn"
        plan.write_text(call("pack", src))
        assert json.loads(call("describe", plan))["version"] == 7
        assert json.loads(call("describe", "--source", src))["version"] == 7


def ordinary(tmp):
    plan, info = describe(tmp, "deadline")
    checked = json.loads(call("describe", "--json", "--source", examples / "deadline.fox"))
    assert checked["status"] == "described" and checked["certified"] is False
    assert all(checked[k] == v for k, v in info.items())
    assert info["required"] == ["state", "event"] and info["ageFields"] == ["ageMs", "ageRangeMs"]
    assert info["events"]["wake"] == dict(mode="wake", fields={})
    assert "after" not in info["events"] and "undo" not in info["events"]
    state = info["states"]["Waiting"]
    assert state["fields"] == info["events"]["Agent.Ready"]["fields"] == info["requests"]["AI.Draft"]["fields"]
    assert state["fields"]["attempt"] == dict(type="Attempt", kind="integer", min=1, max=2)
    due = state["firstExpiryMs"]
    row = dict(state="Waiting", fields=dict(attempt=1), event="Desk.Retry")
    early, late = run(plan, dict(row, ageMs=due - 1), dict(row, ageMs=due))
    assert (early["decision"], late["decision"]) == ("commit", "reject")
    assert [w["port"] for w in late["requests"]] == ["AI.Cancel", "People.Assign"]
    assert all(w["port"] in info["requests"] for w in early["requests"] + late["requests"])

    plan, info = describe(tmp, "rates/before")
    fields = info["events"]["Cart.Submit"]["fields"]
    assert fields["tier"]["values"] == ["Regular", "Express"]
    assert fields["price"] == dict(type="Price", kind="decimal", min="0.01", max="999.99", scale=2)
    args = dict(tier=fields["tier"]["values"][1], price=fields["price"]["min"])
    reply, = run(plan, dict(state="fresh", event=dict(port="Cart.Submit", fields=args)))
    assert reply["fields"] == dict(lane="Priority", price="0.01")

    _, delivery = describe(tmp, "delivery")
    instant = delivery["events"]["Desk.Book"]["fields"]["due"]
    assert instant == dict(kind="instant", type="Time", min=0, max=2**63 - 1, unit="ms")
    source = Path("scientific-guide/uncertainty/cases/assessment.fox")
    data = json.loads(call("describe", "--source", source))
    assert data["events"]["Panel.Score"]["fields"]["cited"] == dict(kind="boolean")


def receipts(tmp):
    plan, info = describe(tmp, "printing", "journal")
    assert info["required"] == ["id", "event"]
    assert info["prior"] == ["history", "checkpoint"] and info["scope"] == ["caseId"]
    assert set(info["events"]["amend"]["fields"]) == {"actor", "amount"}
    assert set(info["events"]["reverse"]["fields"]) == {"actor", "receipt"}
    edits = info["events"]["correct"]["fields"]
    assert edits["receipt"]["kind"] == "key" and "Press" in edits["actor"]["values"]
    # A declared source can still lack authority for a particular edit.
    update = dict(port="correct", fields=dict(actor="Desk", receipt="r", amount=2))
    result, = run(plan, dict(history=[start], id="new", event=update))
    assert result["reason"] == "Unauthorized" and result["history"] == [start]


def linked(tmp):
    plan, info = describe(tmp, "dispatch/flow", "flow")
    assert info["sizes"] == [1, 2] and info["scope"] == ["populationId"]
    assert set(info["events"]) == {"Sale.Store.Purchase", "Pack.Warehouse.Packed"}
    assert set(info["requests"]) == {"Pack.Transport.Collect"}
    assert info["links"] == {"Sale.Packing.Prepare": "Pack.Warehouse.Prepare"}
    internal = dict(port=info["links"]["Sale.Packing.Prepare"], fields=dict(parcel="X"))
    denied, = run(plan, dict(history=[], cases=2, case=1, afterMs=0, event=internal), code=1)
    assert set(denied) == {"error"}

    plan, info = describe(tmp, "recount", "flow")
    assert info["events"]["Run.Desk.Start"]["mode"] == "offer"
    start_offer = next(e for e in info["offers"] if e["port"] == "Run.Desk.Start")
    assert start_offer["fields"] == dict(job="J", total=4)
    row = dict(history=[], cases=1, case=1, afterMs=0)
    changed = dict(start_offer, fields=dict(job="J", total=5))
    ok, denied = run(plan, dict(row, event=start_offer), dict(row, event=changed), code=1)
    assert ok["decision"] == "commit" and set(denied) == {"error"}
    assert info["events"]["Run.correct"]["fields"]["amount"]["values"] == [1]
    assert info["events"]["Run.reverse"]["fields"]["amount"]["values"] == [0]
    assert info["events"]["Run.reverse"]["fields"]["receipt"]["min"] == 1
    # Open journal edits range over the participant's amount domain.
    # The standalone histories use 12-unit jobs outside this small flow's domain.
    small = (examples / "printing.fox").read_text().split("history Recount {")[0]
    (tmp / "printing.fox").write_text(small.replace("Int[1..100000]", "Int[1..4]"))
    source = tmp / "open.fox"
    source.write_text((examples / "recount.fox").read_text().replace("offer Run.correct(1)", "accept Run.correct"))
    editable = tmp / "open.turn"
    editable.write_text(call("pack", source))
    edits = json.loads(call("describe", editable))["events"]["Run.correct"]
    assert edits["fields"]["amount"] == dict(kind="integer", min=1, max=4)
    count = dict(port="Run.Press.Count", fields=dict(job="J", left=2))
    history = [dict(case=1, afterMs=0, event=event) for event in (start_offer, count)]
    changes = [dict(row, history=history, event=dict(port="Run.correct", fields=dict(receipt=1, amount=n)))
               for n in (1, 5)]
    allowed, denied = run(editable, *changes, code=1)
    assert allowed["decision"] == "commit" and set(denied) == {"error"}

    _, nested = describe(tmp, "review/release", "flow")
    assert nested["links"]["Text.Legal.Approval.Signed"] == "Images.Editorial.Desk.Submit"
    assert "Images.Editorial.Desk.Submit" not in nested["events"]
    assert nested["participants"]["Images.Editorial"] == "Publishing.Review"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        for check in (labelled, ordinary, receipts, linked):
            check(Path(work))
    print("Wire types, timer boundary, journal edits, fixed offers and public flow ports agree.")
