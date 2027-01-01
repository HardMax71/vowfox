"""Resume the same public event on both sides of a live representation change."""
from itertools import permutations
from pathlib import Path
import tempfile

from checkpoints import call, run
from journals import pack
from live_layout import mapped
from review import case, population


def signing(folder):
    old, mapping, new = (folder / f"{n}.fox" for n in ("original", "rename", "renamed"))
    text = Path("tests/cases/signing.fox").read_text()
    text += "\nundo { reversible in Waiting on Desk.Sign }\n"
    old.write_text(text)
    new.write_text("\n\n" + text.replace("Waiting", "Pending"))
    mapping.write_text("migrate Office.Signing process Signing { state Waiting -> Pending }")
    # Two distinct spellings with the same long prefix must remain distinct.
    owner = "Agent@eu-" + "0" * 60 + "A"
    other = owner[:-1] + "a"
    waiting = case("A", "Waiting", total=80, person=owner)
    signed = case("B", "Signed", large=True)
    signed["saved"]["stack"] = [dict(state="Waiting", fields=dict(total=80, person=owner))]
    offered = mapped(old, mapping, new, population([waiting, signed]))
    left, right = pack(old), pack(new)
    first, second = offered["replacement"]["rows"]
    assert first["saved"]["fields"] == waiting["saved"]["fields"]
    for raw, plan, state in ((signed, left, "Waiting"), (second, right, "Pending")):
        for event in ("undo", dict(port="undo", fields={})):
            restored, = run(plan, dict(raw["saved"], event=event))
            assert restored["state"] == state and restored["stack"] == []
            assert restored["fields"] == waiting["saved"]["fields"]
    for person in (owner, other):
        for order in permutations([("person", person), ("extra", 70)]):
            event = dict(fields=dict(order), port="Desk.Sign")
            for raw, plan, state in ((waiting, left, "Waiting"), (first, right, "Pending")):
                reply, = run(plan, dict(raw["saved"], event=event))
                assert reply["fields"] == dict(large=person != owner)
                assert reply["stack"] == [dict(state=state, fields=dict(person=owner, total=80))]
    for bad in (dict(person="", extra=70), dict(person="A!", extra=70),
                dict(person=owner, extra=101), dict(person=owner, count=70)):
        event = dict(port="Desk.Sign", fields=bad)
        l, = run(left, dict(waiting["saved"], event=event), code=1)
        r, = run(right, dict(first["saved"], event=event), code=1)
        assert "error" in l and l == r


def rates(folder):
    source = Path("docs/examples/rates")
    old, mapping, new = (folder / f"{n}.fox" for n in ("before", "upgrade", "after"))
    for path in (old, mapping, new):
        path.write_text(("\n" if path == new else "") + (source / path.name).read_text())
    row = case("A", "fresh")
    offered = mapped(old, mapping, new, population([row]))
    moved, = offered["replacement"]["rows"]
    a, b = pack(old), pack(new)
    for price in ("0.01", "99.99", "100.00", "999.99"):
        for tier in ("Regular", "Express"):
            for order in permutations([("price", price), ("tier", tier)]):
                event = dict(port="Cart.Submit", fields=dict(order))
                left, = run(a, dict(row["saved"], event=event))
                right, = run(b, dict(moved["saved"], event=event))
                priority = tier == "Express" or price in ("100.00", "999.99")
                lane = "Priority" if priority else "Standard"
                assert left["fields"] == dict(lane=lane, price=price)
                assert right["fields"] == dict(service=lane, price=price)
    for fields in (dict(price="0.00", tier="Regular"), dict(price="100.0", tier="Regular"),
                   dict(price="100.00", tier=1), dict(price=100, tier="Express"),
                   dict(price="99.99", wrong="Regular")):
        event = dict(port="Cart.Submit", fields=fields)
        l, = run(a, dict(row["saved"], event=event), code=1)
        r, = run(b, dict(moved["saved"], event=event), code=1)
        assert "error" in l and l == r
    # Public storage bounds alone do not describe the meaning of 0 and 1.
    new.write_text(new.read_text().replace("Regular | Express", "Express | Regular"))
    mapped(old, mapping, new, population([row]), 1)


def permits(folder):
    source = Path("scientific-guide/uncertainty/permits")
    paths = [source / f"{n}.fox" for n in ("before", "split", "after")]
    left, right = folder / "old.turn", folder / "new.turn"
    # Keep packed policies out of the source tree.
    left.write_text(call("pack", paths[0]))
    right.write_text(call("pack", paths[2]))
    cases = [case("A", "Waiting", 299999, round=1), case("B", "Waiting", 299999, round=2)]
    replacement = mapped(*paths, population(cases))["replacement"]["rows"]
    for row, item in zip(cases, replacement, strict=True):
        prior, moved = row["saved"], item["saved"]
        for age in (299999, 300000, 300001):
            for event in ("Office.Accept", dict(port="Office.Accept", fields={}), "wake"):
                a, = run(left, dict(prior, ageMs=age, event=event))
                b, = run(right, dict(moved, ageMs=age, event=event))
                for key in ("answers", "requests", "decision", "reason", "ageMs", "wakeInMs"):
                    assert a.get(key) == b.get(key)
                assert a["stack"] == b["stack"] == []
                if event == "wake" and age <= 300000:
                    assert (a["state"], a["fields"]) == ("Waiting", prior["fields"])
                    new_state = "Initial" if prior["fields"]["round"] == 1 else "Appeal"
                    assert (b["state"], b["fields"]) == (new_state, {})
                else:
                    assert (a["state"], a["fields"]) == (b["state"], b["fields"]) == ("Done", {})
                if age > 300000:
                    assert a["requests"] == [dict(port="Clerk.Escalate", fields=prior["fields"])]
                else:
                    assert a["requests"] == []
        # Undo is disabled, but clock validation comes first.
        for saved, plan in ((prior, left), (moved, right)):
            request = {k: v for k, v in saved.items() if k != "ageMs"}
            bounds = dict(min=300000, max=300001)
            error, = run(plan, dict(request, event="undo", ageRangeMs=bounds), code=1)
            assert error["error"].startswith("inconclusive:")
        for event in ("after", "undo", dict(port="wake", fields={"round": 1}),
                      dict(port="Office.File", fields={"round": 3})):
            a, = run(left, dict(prior, event=event), code=1)
            b, = run(right, dict(moved, event=event), code=1)
            assert "error" in a and a == b


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        signing(Path(tmp))
        rates(Path(tmp))
        permits(Path(tmp))
    print("Both editions agree on field order, key equality, undo, deadlines, decimal scales and choice labels.")
