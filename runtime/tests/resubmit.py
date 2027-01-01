"""Resume ordinary replies by copying only the saved fields into a new request."""
import json
from pathlib import Path
import tempfile

from checkpoints import call, run
from live_layout import mapped
from review import case, population


def bundle(folder, path):
    plan = folder / (path.stem + ".turn")
    plan.write_text(call("pack", path))
    return plan


def resume(reply, event, gap=0):
    return dict(state=reply["state"], fields=reply["fields"], stack=reply["stack"],
                ageMs=reply["ageMs"] + gap, event=event)


def expiry(folder):
    root = Path("scientific-guide/uncertainty/permits")
    paths = [root / f"{n}.fox" for n in ("before", "split", "after")]
    rows = [case(str(i), "Waiting", 299999, round=i) for i in (1, 2)]
    moved = mapped(*paths, population(rows))["replacement"]["rows"]
    for path, batch in ((paths[0], rows), (paths[2], moved)):
        plan = bundle(folder, path)
        for row in batch:
            initial = dict(row["saved"], event="wake")
            idle, = run(plan, initial)
            assert idle["decision"] == "idle" and idle["wakeInMs"] == 2
            ontime, = run(plan, resume(idle, "wake", 1))
            assert ontime["ageMs"] == 300000 and ontime["wakeInMs"] == 1
            late = resume(ontime, "Office.Accept", 1)
            refused, = run(plan, late)
            explained = json.loads(call("decide", "--explain", path, "--input", "-", rows=[late]))
            assert len(explained.pop("explanations")) == 2 and explained == refused
            work = [dict(port="Clerk.Escalate", fields=dict(round=int(row["caseId"])))]
            assert refused["answers"] == [
                dict(decision="commit", state="Done", fields={}, requests=work),
                dict(decision="reject", reason="Closed")]
            assert refused["decision"] == "reject" and refused["requests"] == work
            assert refused["ageMs"] == 0 and refused["wakeInMs"] is None
            again, = run(plan, resume(refused, "Office.Accept", 37))
            assert again["state"] == "Done" and again["fields"] == {} and again["stack"] == []
            assert again["ageMs"] == 37 and again["requests"] == [] and again["reason"] == "Closed"
            error, = run(plan, dict(refused, event="wake"), code=1)
            assert "unexpected field" in error["error"]

            del late["ageMs"]
            interval, = run(plan, dict(late, ageRangeMs=dict(min=300001, max=300009)))
            assert interval["ageRangeMs"] == dict(min=0, max=0) and "ageMs" not in interval
            assert interval["wakeInRangeMs"] is None and interval["answers"] == refused["answers"]
            # The successor has no timer. A range is no longer a valid input.
            saved = {k: interval[k] for k in ("state", "fields", "stack")}
            bad, = run(plan, dict(saved, ageRangeMs=interval["ageRangeMs"], event="wake"), code=1)
            assert "requires a timed state" in bad["error"]
            done, = run(plan, dict(saved, event="wake"))
            assert done["state"] == "Done" and done["requests"] == []


def prices(folder):
    root = Path("docs/examples/rates")
    for edition, state, label in (("before", "Priced", "lane"), ("after", "Quoted", "service")):
        plan = bundle(folder, root / f"{edition}.fox")
        for price, lane in (("0.01", "Standard"), ("100.00", "Priority")):
            event = dict(port="Cart.Submit", fields=dict(price=price, tier="Regular"))
            first, = run(plan, dict(state="fresh", event=event))
            second, = run(plan, resume(first, event))
            assert first["state"] == second["state"] == state
            assert first["fields"] == second["fields"] == {"price": price, label: lane}
            assert second["reason"] == "AlreadyPriced"
            lossy = resume(first, event)
            lossy["fields"] = dict(first["fields"], price="100.0")
            error, = run(plan, lossy, code=1)
            assert "$.fields.price" in error["error"]


def undo(folder):
    plan = bundle(folder, Path("docs/examples/budget.fox"))
    reply, = run(plan, dict(state="Draft", fields=dict(limit=20, used=2), ageMs=31, event="wake"))
    for n in (3, 5):
        reserve = dict(port="Owner.Reserve", fields=dict(units=n))
        reply, = run(plan, resume(reply, reserve, 4))
    assert [s["fields"]["used"] for s in reply["stack"]] == [5, 2]
    assert reply["ageMs"] == 39
    for used, depth in ((5, 1), (2, 0)):
        reply, = run(plan, resume(reply, "undo", 2))
        assert reply["fields"] == dict(limit=20, used=used) and len(reply["stack"]) == depth
    assert reply["ageMs"] == 43
    again, = run(plan, resume(reply, "undo"))
    assert again["reason"] == "NothingToUndo" and again["ageMs"] == 43


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        expiry(Path(tmp))
        prices(Path(tmp))
        undo(Path(tmp))
    print("Resumed mapped expiry and refusal, ordered work, fixed-point prices and undo.")
