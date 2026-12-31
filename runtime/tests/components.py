"""Preserve relayed work and shared admission when closing groups of roles separately."""
from pathlib import Path
import tempfile

from checkpoints import call, run
from comparison import compare, witness
from composition import continuations, plan, route_pair, sale, scope
from flow_checkpoints import event
from review import population, review


def extend(paths, uses, offers, *, capacity="", checks=""):
    for path in paths:
        prefix = path.read_text().split("  check")[0]
        link = "  link Sale.Packing.Prepare"
        prefix = prefix.replace(link, uses + link)
        prefix = prefix.replace("  offer Sale.", capacity + "  offer Sale.", 1)
        path.write_text(prefix + offers + "  check possible(Pack.Ready)\n" + checks + "}\n")
        call("check", "--strict", path)


def relay(tmp):
    # The full case has 3 * 2**8 reachable records, over the 512-state budget.
    old, new = route_pair(tmp, relay=True)
    uses = "".join(f"  use Shipping.Relay as N{i} finish Sent\n" for i in range(8))
    offers = "".join(f'  offer N{i}.Store.Receive(parcel = "X")\n' for i in range(8))
    extend((old, new), uses, offers)
    check, = compare(old, new, 0, exact=True)["checks"]
    assert check["method"] == "component closure" and check["sizes"] == [1], check
    assert check["components"] == [
        dict(participants=["Sale", "Relay", "Pack"], states=3, transitions=6),
        *(dict(participants=[f"N{i}"], states=2, transitions=2) for i in range(8)),
    ]
    before, after = plan(old), plan(new)
    notices = [event(f"N{i}.Store.Receive", parcel="X") for i in range(8)]
    saved, = run(before, dict(notices[7], history=notices[:3], cases=1, scope=scope))
    rows = [dict(caseId="1", revision=4)]
    raw = dict(population(rows, checkpoint=saved["checkpoint"]), populationId="orders")
    result = review(old, new, raw)
    assert result["checks"] == [check]
    probes = notices + [event(sale, parcel=k, label=k) for k in ("X", "Y")]
    left = continuations(before, raw["current"], 1, probes)
    right = continuations(after, result["replacement"], 1, probes)
    assert left == right
    assert [r["decision"] for r in left] == ["blocked"] * 3 + ["commit"] * 4 + ["blocked"] + ["commit"] * 2
    assert [r["requests"][0]["fields"]["parcel"] for r in left[-2:]] == ["X", "Y"]

    # A mixed pair reaches the same terminal tags while changing the work.
    for path in old, new:
        path.write_text(path.read_text().replace("  check possible(Pack.Ready)",
            f'  offer {sale}(parcel = "X", label = "Y")\n  check possible(Pack.Ready)'))
    step, = witness(old, new, "work", exact=True)["steps"]
    assert step["beforeReply"]["requests"] == []
    assert step["afterReply"]["requests"] == [dict(port="Pack.Transport.Collect", fields=dict(parcel="X"))]
    print("19 component states and 22 transitions cover 768 case records. Mixed work still replays.")


def shared(tmp):
    old, new = route_pair(tmp, relay=True)
    uses = "".join(f"  use Shipping.Pack as N{i} finish Ready\n" for i in range(2))
    offers = "".join(f'  offer N{i}.Warehouse.{tag}(parcel = "X")\n'
                     for i in range(2) for tag in ("Prepare", "Packed"))
    extend((old, new), uses, offers, capacity="  capacity Bench 1 when N0.Waiting | N1.Waiting\n",
           checks="  check 2 cases always(not (N0.Waiting[1] and N1.Waiting[2]))\n")
    check, = compare(old, new, 0, exact=True)["checks"]
    assert check["method"] == "component closure" and check["sizes"] == [1, 2], check
    assert [group["states"] for group in check["components"]] == [3, 3, 3]
    assert check["capacities"][0]["limit"] == 1
    for bundle in (plan(old), plan(new)):
        for i, j in ((0, 1), (1, 0)):
            take = event(f"N{i}.Warehouse.Prepare", case=i+1, parcel="X")
            other = event(f"N{j}.Warehouse.Prepare", case=j+1, parcel="X")
            free = event(f"N{i}.Warehouse.Packed", case=i+1, parcel="X")
            history = []
            for x, expected in ((take, "commit"), (other, "blocked"), (free, "commit"), (other, "commit")):
                reply, = run(bundle, dict(x, cases=2, history=history))
                assert reply["decision"] == expected
                if expected == "commit":
                    history.append(x)
                assert reply["history"] == history
                assert reply["requests"] == ([dict(port=f"N{i}.Transport.Collect", fields=dict(parcel="X"))]
                                             if x == free else [])
    print("One bench still blocks the other component across cases in both orders.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        relay(Path(folder) / "notices")
        shared(Path(folder) / "shared")
