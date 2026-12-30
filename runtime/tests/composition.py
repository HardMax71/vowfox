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


def snapshot(before, size, parcel):
    sale_event = event(sale, case=size, parcel=parcel)
    first, = run(before, dict(sale_event, scope=scope, cases=size, history=[]))
    assert first["decision"] == "commit" and not first["requests"]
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


def correlated(tmp):
    # Each purchase queues two deliveries with the same parcel. The
    # local product also tries Prepare(X), Packed(Y), which is impossible
    # here. Only the full comparison can establish the correlation.
    sources = pair(tmp / "paired")
    for flow in sources:
        sender = flow.with_name("sale.fox")
        sender.write_text(sender.read_text()
                          .replace("sink Packing = Prepare(parcel: Parcel)",
                                   "sink Packing = Prepare(parcel: Parcel) | Packed(parcel: Parcel)")
                          .replace("emit Packing.Prepare(parcel)",
                                   "emit Packing.Prepare(parcel) emit Packing.Packed(parcel)")
                          .replace("[Packing.Prepare(parcel = event.parcel)]",
                                   "[Packing.Prepare(parcel = event.parcel), Packing.Packed(parcel = event.parcel)]"))
        flow.write_text(flow.read_text().split("  capacity")[0] + """  link Sale.Packing.Packed -> Pack.Warehouse.Packed
  offer Sale.Store.Purchase(parcel = "X")
  offer Sale.Store.Purchase(parcel = "Y")
  check possible(finished)
  check 2 cases possible(Pack.Ready[2])
}
""")
        call("check", "--strict", flow)
    result = compare(*sources, 0, exact=True)
    assert result["method"] == "finite closure"
    assert [row["states"] for row in result["checks"]] == [3, 9]
    print("Paired internal deliveries agree. The unreachable mismatch requires whole-flow closure.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        preserved(root)
        for port in (sale, packed):
            widened(root, port)
        correlated(root)
