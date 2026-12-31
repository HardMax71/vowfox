"""One child comparison for all dispatch sizes. Exercise every source of its inputs."""
from pathlib import Path
import json
import shutil
import tempfile

from checkpoints import call, run
from comparison import compare, witness
from flow_checkpoints import event
from review import population, review

overlay = Path("scientific-guide/uncertainty/substitution")
sale, packed = "Sale.Store.Purchase", "Pack.Warehouse.Packed"
scope = dict(populationId="orders", edition="1")


def pair(root, extra=None, benches=1):
    flow = (overlay / "flow.fox").read_text()
    if extra:
        flow = flow.replace("  check possible(Pack.Waiting)",
                            f'  offer {extra}(parcel = "Y")\n  check possible(Pack.Waiting)')
    if benches != 1:
        flow = flow.replace("Bench 1", f"Bench {benches}")
        for size in (2, 32):
            flow = flow.replace(f"{size} cases always(not (Pack.Waiting[1] and Pack.Waiting[2]))",
                                f"{size} cases possible(Pack.Waiting[1])")
    sources = []
    for side in ("original", "replacement"):
        folder = root / side
        shutil.copytree("docs/examples/dispatch", folder)
        if side == "replacement":
            shutil.copyfile(overlay / "pack.fox", folder / "pack.fox")
        src = folder / "flow.fox"
        src.write_text(flow)
        call("check", "--strict", src)
        sources.append(src)
    return sources


def plan(src):
    target = src.with_suffix(".turn")
    target.write_text(call("pack", src))
    return target


def snapshot(before, size, parcel, **extra):
    sale_event = event(sale, case=size, parcel=parcel, **extra)
    first, = run(before, dict(sale_event, scope=scope, cases=size, history=[]))
    expected = [dict(port="Pack.Transport.Collect", fields=dict(parcel=parcel))] if extra else []
    assert first["decision"] == "commit" and first["requests"] == expected
    rows = [dict(caseId=str(i), revision=int(i == size)) for i in range(1, size+1)]
    return dict(population(rows, checkpoint=first["checkpoint"]), populationId="orders")


def continuations(bundle, batch, size, probes):
    owner = dict(scope, edition=str(batch["edition"]))
    replies = run(bundle, *(dict(probe, scope=owner, cases=size, checkpoint=batch["checkpoint"])
                            for probe in probes))
    for reply in replies:
        reply["data"] = reply.pop("checkpoint")["data"]
    return replies


def preserved(tmp):
    old, new = pair(tmp / "small")
    check, = compare(old, new, 0, exact=True)["checks"]
    assert check["method"] == "child substitution" and check["sizes"] == [1, 2, 32]
    assert (check["localStates"], check["localTransitions"]) == (5, 8)
    assert check["capacities"] == [dict(name="Bench", limit=1, members=["Pack.Waiting"])]
    assert {e["port"] for e in check["offers"]} == {sale, packed}
    forwarded = dict(port="Pack.Warehouse.Prepare", fields=dict(parcel="X"))
    assert check["deliveries"] == [{"from": "Sale.Packing.Prepare", "event": forwarded}]
    seller, packer = check["children"]
    assert seller["inputs"] == [event(sale, parcel="X")["event"]]
    assert packer["inputs"] == [event(packed, parcel="X")["event"], forwarded]
    assert all(c["transitions"] == c["states"] * len(c["inputs"]) for c in check["children"])
    before, after = plan(old), plan(new)
    raw = snapshot(before, 32, "X")
    passed = review(old, new, raw)
    assert passed["checks"] == [dict(check, sizes=[32])]
    probes = [event(port, case=i, parcel="X", ms=10**30)
              for i in range(1, 33) for port in (sale, packed)]
    left = continuations(before, raw["current"], 32, probes)
    right = continuations(after, passed["replacement"], 32, probes)
    assert left == right
    assert [r["decision"] for r in left] == ["blocked"] * 63 + ["commit"]
    assert left[-1]["requests"] == [dict(port="Pack.Transport.Collect", fields=dict(parcel="X"))]
    stale = dict(raw["current"], rows=raw["current"]["rows"][:-1] + [dict(caseId="32", revision=2)])
    review(old, new, dict(raw, current=stale), 1)
    print("Five local states, eight transitions. All 64 calls agree with order 32 holding the bench.")

    # The same two child guarantees apply with two benches, provided
    # both editions have the same limits. Changing just one breaks it.
    more, other = pair(tmp / "large", benches=2)
    again, = compare(more, other, 0, exact=True)["checks"]
    assert again["children"] == check["children"] and again["capacities"][0]["limit"] == 2
    assert witness(old, other, "decision", exact=True)["cases"] == 2
    print("Both parents can change together. A unilateral second bench changes admission.")


def widened(tmp, port):
    old, new = pair(tmp / port, extra=port)
    path = witness(old, new, "work", exact=True)["steps"]
    purchase, completion = ("Y", "X") if port == sale else ("X", "Y")
    assert [step["event"]["fields"]["parcel"] for step in path] == [purchase, completion]
    assert path[1]["beforeReply"]["decision"] == "blocked"
    assert path[1]["afterReply"]["requests"][0]["fields"] == {"parcel": purchase}

    before, after = plan(old), plan(new)
    raw = snapshot(before, 2, purchase)
    result = review(old, new, raw, 1)
    assert "checkpoint" not in json.dumps(result)
    trace = result["witness"]
    assert trace["steps"] == [event(packed, case=2, parcel=completion)]
    for side, bundle in [("before", before), ("after", after)]:
        row = dict(trace["steps"][0], cases=2, history=[event(sale, case=2, parcel=purchase)])
        reply, = run(bundle, row)
        reply.pop("history")
        assert reply == trace[side]
    print(f"{port} admits Y. Both a fresh and a saved disagreement replay.")


def route_pair(tmp, relay=False, mismatch=False):
    """Both parents can send X and Y. Only the widened offer allows a mixed pair."""
    paths = []
    for side in ("original", "replacement"):
        folder = tmp / side
        shutil.copytree(overlay / "paired", folder)
        if side == "replacement":
            shutil.copyfile(overlay / "pack.fox", folder / "pack.fox")
        flow = folder / ("via-relay.fox" if relay else "flow.fox")
        if mismatch:
            flow.write_text(flow.read_text().replace("  check possible(finished)",
                '  offer Sale.Store.Purchase(parcel = "X", label = "Y")\n  check possible(finished)'))
        call("check", "--strict", flow)
        paths.append(flow)
    return paths


def live_orders(old, new, before, mixed):
    # The mixed parcel is a real difference from fresh. Once all 32 orders
    # are complete, only the two distinct completed states remain.
    events = [event(sale, case=i, parcel=k, label=k)
              for i, k in enumerate(["X", "Y"] * 16, 1)]
    def roster(n):
        last, = run(before, dict(events[n-1], cases=32, scope=scope, history=events[:n-1]))
        assert last["decision"] == "commit"
        rows = [dict(caseId=str(i), revision=int(i <= n)) for i in range(1, 33)]
        return dict(population(rows, checkpoint=last["checkpoint"]), populationId="orders")

    check, = review(old, new, roster(32))["checks"]
    assert check["method"] == "live case closure" and check["sizes"] == [32], check
    assert (check["caseStates"], check["caseTransitions"]) == (2, 6), check
    loss = review(old, new, roster(31), 1)
    assert "checkpoint" not in json.dumps(loss)
    assert loss["witness"]["steps"] == [dict(mixed, case=32)], loss["witness"]


def correlated(tmp, relay):
    old, new = route_pair(tmp / "safe", relay)
    check, = compare(old, new, 0, exact=True)["checks"]
    assert check["sizes"] == [1, 2, 32]
    if relay:
        assert check["method"] == "case closure"
        assert check["participants"] == ["Sale", "Relay", "Pack"]
        assert (check["caseStates"], check["caseTransitions"]) == (3, 6)
    else:
        assert check["method"] == "child substitution"
        assert (check["localStates"], check["localTransitions"], check["maxInputBlock"]) == (6, 12, 2)
        sender, receiver = check["children"]
        assert len(sender["inputBlocks"]) == len(receiver["inputBlocks"]) == 2
        expected = [[event(port, parcel=k)["event"] for port in ("Pack.Warehouse.Prepare", packed)]
                    for k in ("X", "Y")]
        assert all(block in receiver["inputBlocks"] for block in expected)
        assert [[d["event"] for d in batch] for batch in check["deliveryBlocks"]] == receiver["inputBlocks"]
        assert check["deliveries"] == [d for batch in check["deliveryBlocks"] for d in batch]

    before, after = plan(old), plan(new)
    raw = snapshot(before, 32, "Y", label="Y")
    migrated = review(old, new, raw)
    assert migrated["checks"] == [dict(check, sizes=[32])]
    probes = [event(sale, case=i, parcel=k, label=k) for i in range(1, 33) for k in ("X", "Y")]
    left = continuations(before, raw["current"], 32, probes)
    right = continuations(after, migrated["replacement"], 32, probes)
    assert left == right
    assert [r["decision"] for r in left] == ["commit"] * 62 + ["blocked"] * 2
    assert [r["requests"][0]["fields"]["parcel"] for r in left[:-2]] == ["X", "Y"] * 31

    # Compare identical versions via the independent population search.
    # This path deliberately bypasses both compositional arguments.
    for src in old, new:
        src.write_text(src.read_text().split("  check 32 cases")[0] + "}\n")
        graph = compare(src, src, 0, exact=True)
        assert graph["method"] == "finite closure"
        assert [(r["states"], r["transitions"]) for r in graph["checks"]] == [(3, 6), (9, 36)]

    old, new = route_pair(tmp / "mixed", relay, mismatch=True)
    mixed = event(sale, parcel="X", label="Y")
    step, = witness(old, new, "work", exact=True)["steps"]
    assert step["event"] == mixed["event"] and step["beforeReply"]["requests"] == []
    assert step["afterReply"]["requests"] == [dict(port="Pack.Transport.Collect", fields=dict(parcel="X"))]
    before, after = plan(old), plan(new)
    if relay:
        live_orders(old, new, before, mixed)
    raw = snapshot(before, 2, "X", label="X")
    loss = review(old, new, raw, 1)
    assert "checkpoint" not in json.dumps(loss)
    trace = loss["witness"]
    assert trace["steps"] == [mixed]
    for side, bundle in [("before", before), ("after", after)]:
        row = dict(mixed, cases=2, history=[event(sale, case=2, parcel="X", label="X")])
        reply, = run(bundle, row)
        reply.pop("history")
        assert reply == trace[side]
    print(check["method"], "covers 32 orders. A mixed pair replays from fresh and from a checkpoint.")


def shared_slot(old, new):
    # The independent Notice desk has three states, but at most one case
    # can hold the queue. With twelve labelled orders this gives 28,672
    # reachable populations. Previously the 512-state search gave up.
    check, = compare(old, new, 0, exact=True)["checks"]
    assert check["method"] == "case closure" and check["sizes"] == [1, 2, 12]
    assert (check["caseStates"], check["caseTransitions"]) == (3, 9)
    before, after = plan(old), plan(new)
    receive, close = "Notice.Store.Receive", "Notice.Store.Close"
    first, = run(before, dict(event(receive, case=12, parcel="Y"), cases=12, scope=scope, history=[]))
    assert first["decision"] == "commit"
    rows = [dict(caseId=str(i), revision=int(i == 12)) for i in range(1, 13)]
    raw = dict(population(rows, checkpoint=first["checkpoint"]), populationId="orders")
    passed = review(old, new, raw)
    assert passed["checks"] == [dict(check, sizes=[12])]
    probes = [q for i in range(1, 13) for q in (
        event(sale, case=i, parcel="X", label="Y"),
        event(receive, case=i, parcel="Y"), event(close, case=i))]
    left = continuations(before, raw["current"], 12, probes)
    right = continuations(after, passed["replacement"], 12, probes)
    assert left == right and all(r["requests"] == [] for r in left)
    assert [r["decision"] for r in left] == ["blocked"] * 35 + ["commit"]

    # A proposal that fits alone can still be blocked by another order.
    # Releasing order 12's slot lets the first order take it.
    for bundle, batch in [(before, raw["current"]), (after, passed["replacement"])]:
        frame = dict(cases=12, scope=dict(scope, edition=str(batch["edition"])), checkpoint=batch["checkpoint"])
        released, = run(bundle, dict(event(close, case=12), **frame))
        frame["checkpoint"] = released["checkpoint"]
        accepted, = run(bundle, dict(event(receive, case=1, parcel="Y"), **frame))
        assert accepted["decision"] == "commit"
        assert accepted["requests"] == [dict(port="Notice.Packing.Packed", fields=dict(parcel="Y"))]


def capacity(tmp):
    # Sale and Relay must occupy two units in a single proposal. A separate
    # desk can receive and close notices even when purchases always fail.
    narrow = None
    for slots in (1, 2):
        paths = route_pair(tmp / str(slots), relay=True, mismatch=True)
        for flow in paths:
            for file, state in [("sale.fox", "Confirmed"), ("relay.fox", "Sent")]:
                p = flow.with_name(file)
                text = p.read_text().replace("source Store = ", "source Store = Close | ")
                text = text.replace("\n  start Store", " | Archived\n  start Store")
                text = text.replace("  otherwise", f"  in {state} {{ on Store.Close -> Archived }}\n  otherwise")
                text += f"contract Archive {{ in {state} on Store.Close must commit Archived requests exactly [] }}\n"
                p.write_text(text)
            flow.write_text(flow.read_text().split("  offer")[0]
                .replace("finish Confirmed", "finish Archived").replace("finish Sent", "finish Archived")
                .replace("  link Sale.Packing.Prepare",
                         "  use Shipping.Relay as Notice finish Archived\n  link Sale.Packing.Prepare")
                + f"  capacity Gate {slots} when Sale.Confirmed | Relay.Sent\n"
                + "  capacity Queue 1 when Notice.Sent\n"
                + '  offer Sale.Store.Purchase(parcel = "X", label = "Y")\n'
                + '  offer Notice.Store.Receive(parcel = "Y")\n  offer Notice.Store.Close\n'
                + "  check always(not finished)\n  check 2 cases always(not Sale.Archived[2])\n"
                + "  check 12 cases always(not Sale.Archived[12])\n}\n")
        if slots == 1:
            narrow = paths[0]
            shared_slot(*paths)
            for src in paths:
                reply, = run(plan(src), dict(event(sale, parcel="X", label="Y"), cases=1, history=[]))
                assert reply["decision"] == "blocked" and reply["requests"] == []
        else:
            assert witness(*paths, "work", exact=True)["steps"][0]["event"]["fields"]["label"] == "Y"
            step, = witness(narrow, paths[1], "work", exact=True)["steps"]
            assert step["beforeReply"]["decision"] == "blocked" and step["afterReply"]["decision"] == "commit"
    print("Three states and nine transitions cover twelve orders. A two-unit gate exposes the mismatch.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        preserved(root)
        for port in (sale, packed):
            widened(root, port)
        correlated(root / "direct", False)
        correlated(root / "relay", True)
        capacity(root / "capacity")
