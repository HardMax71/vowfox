"""Replay diff witnesses against separately packed, checked policies."""
import json
from pathlib import Path
import shutil
import tempfile

from checkpoints import call, run

examples = Path("docs/examples")


def compare(before, after, code=1, *, exact=False):
    flags = ["--exact"] if exact else []
    report = json.loads(call("diff", "--json", *flags, before, after, code=code))
    assert report["status"] == {0: "equivalent" if exact else "unchanged", 1: "changed", 3: "inconclusive"}[code], report
    assert report["certified"] is False
    return report


def replay_side(plan, trace, side):
    rows = trace["steps"]
    flow = "cases" in trace
    prior = dict(cases=trace["cases"], history=[]) if flow else dict(state="fresh")
    for step in rows:
        req = step[side + "Request"]
        if flow:
            assert req == dict(prior, case=step["case"], afterMs=step["afterMs"], event=step["event"])
        else:
            assert req == dict(prior, ageMs=prior.get("ageMs", 0)+step["afterMs"], event=step["event"])
        if side + "Error" in step:
            assert step is rows[-1] and step["difference"] == "availability"
            assert run(plan, req, code=1) == [{"error": step[side + "Error"]}]
            continue
        reply, = run(plan, req)
        assert reply == step[side + "Reply"]
        if flow:
            prior = dict(cases=trace["cases"], history=reply["history"])
        else:
            prior = {k: reply[k] for k in ("state", "fields", "ageMs", "stack")}

    for key in ("afterScheduling", "wakeOrder"):
        if key not in trace:
            continue
        turn = trace[key]
        exchanges = turn[side]
        root = rows[-1][side + "Request"]
        history, work = root["history"], []
        for i, exchange in enumerate(exchanges):
            req = exchange["request"]
            assert req["history"] == history and req["case"] == root["case"]
            assert req["afterMs"] == (0 if i else root["afterMs"])
            if key == "afterScheduling" and i + 1 == len(exchanges):
                assert req["event"] == root["event"]
            else:
                assert req["event"].endswith(".wake")
            reply, = run(plan, req)
            assert reply == exchange["reply"]
            history = reply["history"]
            work.extend(reply["requests"])
            if reply["pendingWake"] and i + 1 < len(exchanges):
                assert exchanges[i+1]["request"]["event"] == reply["pendingWake"]["event"]
        assert work == turn[side+"Work"]


def witness(before, after, kind, *, exact=False):
    result = compare(before, after, exact=exact)
    trace, = [c for c in result["changes"] if c["kind"] == "execution_trace"]
    assert trace["difference"] == trace["steps"][-1]["difference"] == kind, trace["message"]
    assert trace["start"] == "fresh"
    if not exact:
        assert len(trace["steps"]) <= trace["search"]["maxSteps"]
    with tempfile.TemporaryDirectory() as d:
        for side, source in [("before", before), ("after", after)]:
            plan = Path(d) / (side+".turn")
            plan.write_text(call("pack", source))
            replay_side(plan, trace, side)
    if "probe" in trace:
        ask = json.loads(call("ask", "--json", "--input", "-", before, after, rows=[trace["probe"]]))
        assert ask["status"] == "ask" and ask["worstCaseQuestions"] == 1
        assert [o["reply"] for o in ask["possibleReplies"]] == [
            trace["steps"][-1][side+"Reply"] for side in ["before", "after"]]
    print(before.name, kind, len(trace["steps"]), "steps replayed")
    return trace


def deadline(tmp):
    old = examples / "handoff.fox"
    new = tmp / "later.fox"
    new.write_text(old.read_text().replace("5min", "6min"))
    trace = witness(old, new, "work")
    start, wake = trace["steps"]
    assert start["difference"] == "clock"
    assert wake["afterMs"] == 300001 and wake["beforeReply"]["requests"][0]["port"] == "Human.Assign"
    assert wake["afterReply"]["requests"] == [] and "probe" in trace
    trace = witness(old, new, "clock", exact=True)
    assert trace["steps"][0]["beforeReply"]["wakeInMs"] == 300001
    assert trace["steps"][0]["afterReply"]["wakeInMs"] == 360001


def rights(tmp):
    old = examples / "budget.fox"
    new = tmp / "permanent.fox"
    new.write_text(old.read_text().split("undo {")[0])
    trace = witness(old, new, "record")
    reserve = trace["steps"][-1]
    a, b = reserve["beforeReply"], reserve["afterReply"]
    assert a["decision"] == b["decision"] == "commit" and a["fields"] == b["fields"]
    assert len(a["stack"]) == 1 and b["stack"] == []

    old = examples / "recount.fox"
    new = tmp / "recount.fox"
    shutil.copy(examples / "printing.fox", tmp)
    new.write_text(old.read_text().replace("offer Run.correct(1)",
                                          "offer Run.correct(1)\n  offer Run.correct(2)"))
    trace = witness(old, new, "availability")
    assert "afterScheduling" not in trace and "probe" not in trace
    edit = trace["steps"][-1]
    assert edit["event"] == dict(port="Run.correct", fields=dict(receipt=1, amount=2))
    assert "beforeError" in edit and edit["afterReply"]["decision"] == "commit"


def capacity(tmp):
    for d, n in [("one", 1), ("two", 2)]:
        path = tmp / d
        shutil.copytree(examples / "dispatch", path)
        source = path / "flow.fox"
        text = source.read_text().replace("capacity Bench 1", f"capacity Bench {n}")
        # Keep the same satisfiable population claim in both versions.
        source.write_text(text.split("  check 2 cases")[0]+"  check 2 cases possible(Pack.Waiting[1])\n}\n")
    old, new = (tmp / d / "flow.fox" for d in ["one", "two"])
    assert compare(old, old, 0)["changes"] == []
    trace = witness(old, new, "decision")
    assert trace["cases"] == 2 and "probe" in trace
    a, b = trace["steps"]
    assert a["case"] != b["case"]
    assert b["beforeReply"]["decision"] == "blocked" and b["afterReply"]["decision"] == "commit"
    # Cosmetic changes, renamed participants and disjoint population
    # claims need explicit scope. A search miss never certifies equivalence.
    new.write_text(old.read_text()+"\n")
    miss, = compare(old, new, 3)["changes"]
    assert miss["kind"] == "execution_search" and len(miss["searches"]) == 2
    new.write_text(old.read_text().replace("as Sale", "as Sales").replace("Sale.", "Sales."))
    assert "aliases" in compare(old, new, 3)["changes"][0]["message"]
    new.write_text(old.read_text().split("  check ")[0]+"  check 3 cases possible(Pack.Waiting[1])\n}\n")
    assert "population" in compare(old, new, 3)["changes"][0]["message"]


def nested(tmp):
    old = examples / "review/release.fox"
    new = tmp / "nested/release.fox"
    shutil.copytree(old.parent, new.parent)
    step = new.parent / "step.fox"
    source = step.read_text().replace("process SignOff", "sink Audit = Filed(document: Document)\n\nprocess SignOff")
    source = source.replace("emit Approval.Signed(document)\n", "emit Approval.Signed(document) emit Audit.Filed(document)\n")
    source = source.replace("Approval.Signed(document = state.document)]",
                            "Approval.Signed(document = state.document), Audit.Filed(document = state.document)]")
    step.write_text(source.replace("emit Approval.Signed(document = draft)",
                                   "emit Approval.Signed(document = draft) emit Audit.Filed(document = draft)"))
    assert old.read_bytes() == new.read_bytes()
    trace = witness(old, new, "work")
    a, b = trace["steps"]
    assert a["event"]["port"] == "Text.Editorial.Desk.Submit"
    assert b["event"]["port"] == "Text.Editorial.Reviewer.Sign"
    assert b["beforeReply"]["requests"] == []
    assert b["afterReply"]["requests"][0]["port"] == "Text.Editorial.Audit.Filed"


def timed_flow(tmp):
    old = examples / "advanced/checkout.fox"
    new = tmp / "shop/checkout.fox"
    new.parent.mkdir()
    shutil.copy(old, new)
    src = (old.parent / "stripe.fox").read_text()
    child = new.parent / "stripe.fox"
    # A stale expected result must fail the dependency check, even though
    # a real change and a failed check both use exit code 1.
    child.write_text(src.replace("30min", "31min"))
    failed = json.loads(call("diff", "--json", old, new, code=1))
    assert failed["status"] == "failed" and failed["diagnostics"][0]["code"] == "example"
    child.write_text(src.replace("999.99", "999.98"))
    assert "field types" in compare(old, new, 3)["changes"][0]["message"]
    mixed = json.loads(call("diff", "--json", examples / "handoff.fox", old, code=3))
    assert mixed["status"] == "inconclusive" and "different input protocols" in mixed["diagnostics"][0]["message"]
    child.write_text(src.replace("30min", "31min").replace("1800001ms", "1860001ms"))
    trace = witness(old, new, "availability")
    assert "probe" not in trace
    first, paid = trace["steps"]
    assert first["difference"] == "clock" and paid["afterMs"] == 1800001
    assert "beforeError" in paid and paid["event"]["port"] == "Cart.Checkout.Paid"
    scheduled = trace["afterScheduling"]
    assert [r["port"] for r in scheduled["beforeWork"]] == ["Cart.Stock.Release", "Cart.Desk.Reconcile"]
    assert [r["port"] for r in scheduled["afterWork"]] == ["Cart.Stock.Ship"]
    assert len(scheduled["before"]) == 2 and len(scheduled["after"]) == 1


def tied(tmp):
    # One linked batch starts both clocks. At the old boundary the
    # second role has priority even over the first role's late answer.
    base = Path(__file__).parent / "tied"
    old, new = tmp / "early", tmp / "late"
    for folder, minutes in [(old, "5min"), (new, "6min")]:
        shutil.copytree(base, folder)
        source = (examples / "handoff.fox").read_text().replace("5min", minutes)
        (folder / "handoff.fox").write_text(source)
    timed = old / "flow.fox"
    assert compare(timed, timed, 0, exact=True)["method"] == "bound model equality"
    # The first wake hint changes as soon as the batch opens both roles.
    assert len(witness(timed, new / "flow.fox", "clock", exact=True)["steps"]) == 1
    trace = witness(timed, new / "flow.fox", "availability")
    scheduled = trace["afterScheduling"]
    first, second, arrival = scheduled["before"]
    assert first["request"]["event"] == "A.wake"
    assert first["reply"]["pendingWake"] == dict(case=1, afterMs=0, event="B.wake")
    assert second["reply"]["pendingWake"] is None
    assert arrival["reply"]["decision"] == "blocked"
    assert [w["port"] for w in scheduled["beforeWork"]] == ["A.Human.Assign", "B.Human.Assign"]
    assert scheduled["afterWork"] == [] and scheduled["after"][0]["reply"]["decision"] == "commit"
    # Exactly the same deadlines, but the second declaration now wins.
    swapped = tmp / "swapped"
    shutil.copytree(old, swapped)
    path = swapped / "flow.fox"
    lines = path.read_text().splitlines()
    lines[2], lines[3] = lines[3], lines[2]
    path.write_text("\n".join(lines) + "\n")
    order = witness(timed, path, "availability", exact=True)["wakeOrder"]
    for side, roles in [("before", "AB"), ("after", "BA")]:
        assert [x["request"]["event"] for x in order[side]] == [a + ".wake" for a in roles]
        assert [x["port"] for x in order[side + "Work"]] == [a + ".Human.Assign" for a in roles]


def beyond_limit(tmp):
    # The first eight replies coincide. Prove the miss is real by running
    # the ninth input through both packed flows independently of diff.
    states = [f"Stage{i}" for i in range(1, 9)] + ["Done"]
    versions = []
    for action in ["Publish", "Review"]:
        directory = tmp / action
        directory.mkdir()
        flow = directory / "flow.fox"
        flow.write_text("""flow Steps {
  use Test.Stages as X finish Done
  accept X.Desk.Step
  check possible(finished)
}
""")
        versions.append(flow)
        rules, contracts = [], []
        for i, state in enumerate(states):
            prev = states[i-1] if i else "fresh"
            work = "Queue." + action if state == "Done" else ""
            rule = "Desk.Step -> " + state + (" emit " + work if work else "")
            rules.append(f"  in {prev} {{ on {rule} }}" if i else "  start " + rule)
            contracts.append(f"contract Move{i} {{ in {prev} on Desk.Step must commit {state} "
                             f"requests exactly [{work}] }}")
        (directory / "stages.fox").write_text("\n".join([
            "module Test.Stages", "key CaseId", "source Desk = Step", "sink Queue = Publish | Review",
            "process Stages by CaseId {", "  state " + " | ".join(states), *rules,
            "  otherwise reject Closed", "}", "contracts complete otherwise reject Closed", *contracts, ""]))
    miss, = compare(*versions, code=3)["changes"]
    search, = miss["searches"]
    assert miss["kind"] == "execution_search" and search["depthTried"] == search["maxSteps"] == 8
    word = dict(case=1, afterMs=0, event=dict(port="X.Desk.Step", fields={}))
    requests = [dict(word, cases=1, history=[word]*i) for i in range(len(states))]
    results = []
    for source in versions:
        plan = source.with_suffix(".turn")
        plan.write_text(call("pack", source))
        results.append(run(plan, *requests))
    a, b = results
    assert a[:-1] == b[:-1]
    assert a[-1]["requests"][0]["port"] == "X.Queue.Publish"
    assert b[-1]["requests"][0]["port"] == "X.Queue.Review"
    assert len(witness(*versions, "work", exact=True)["steps"]) == 9
    print("Inconclusive at eight steps, distinct work reproduced at nine")


def exact_controls(tmp):
    old = examples / "heartbeat.fox"
    new = tmp / "loop.fox"
    new.write_text(old.read_text().replace("OneNotice", "SingleNotice"))
    assert compare(old, new)["changes"]  # declared requirement renamed
    result = compare(old, new, 0, exact=True)
    assert result["checks"] == [dict(states=3, transitions=12)]
    assert result["contractsCompared"] is False
    # The unbounded retry loop and expiry are checked from every frame.
    for name in ["deadline", "reservations", "recount"]:
        source = examples / (name + ".fox")
        edit = tmp / name / source.name
        edit.parent.mkdir()
        for child in ["printing", "budget"]:
            shutil.copy(examples / (child + ".fox"), edit.parent)
        text = source.read_text()
        if name == "deadline":
            text = text.replace("5min", "300000ms")
        edit.write_text(text+"\n")
        report = compare(source, edit, 0, exact=True)
        print(name, report["checks"])
        assert report["checks"][0]["states"] > 1

    for name, protocol in [("printing", "journal"), ("parallel", "linked")]:
        src = examples / (name+".fox")
        result = compare(src, src, 0, exact=True)
        assert result["checks"][0]["protocol"] == protocol
        assert result["method"] == "bound model equality"


def symbolic(tmp):
    old = examples / "limit.fox"
    new = tmp / "large.fox"
    original = old.read_text()
    new.write_text(original.replace("< 5000", "<= 4999").replace(">= 5000", "> 4999"))
    report = compare(old, new, 0, exact=True)
    assert report["method"] == "symbolic guards"
    assert report["checks"] == [dict(method="symbolic guards", routes=3, cells=2, booleanCells=2,
                                     excludedCells=0, atomLimit=32, cellLimit=1024)]
    new.write_text(original.replace("amount < 5000 -> Auto", "amount >= 5000 -> Review")
                   .replace("else -> Review", "else -> Auto"))
    assert compare(old, new, 0, exact=True)["method"] == "symbolic guards"
    new.write_text(original.replace("< 5000", "<= 5000").replace(">= 5000", "> 5000"))
    trace = witness(old, new, "record", exact=True)
    assert trace["probe"]["request"]["event"]["fields"] == {"amount": 5000}
    # The first sampled quantity gives equal output. The expression must
    # agree throughout the cell, including all other input amounts.
    copied = tmp / "copied.fox"
    body = Path("scientific-guide/uncertainty/cases/legacy.fox").read_text().replace("1..3", "1..50000")
    copied.write_text(body)
    new.write_text(body.replace("value = quoted", "value = 1").replace("value = state.quoted", "value = 1"))
    witness(copied, new, "work", exact=True)
    new.write_text(body.replace("value = quoted", "value = revised")
                   .replace("value = state.quoted", "value = state.revised"))
    # Off-diagonal records prevent global equality. The launch rule
    # establishes a stronger predicate on all reachable records.
    facts, = compare(copied, new, 0, exact=True)["checks"]
    assert facts == dict(method="inductive field equalities",
                         equalities=[dict(state="Active", left="quoted", right="revised")])
    print("50,000 amounts covered by two guard combinations. Copied amounts checked symbolically.")


def joint_fields(tmp):
    # Both single-field samples have zero in one field. Only a joint input
    # in the full Cartesian product reaches the modified branch.
    sources = []
    for action in ["Issue", "Hold"]:
        folder = tmp / ("joint" + action)
        folder.mkdir()
        src = folder / "flow.fox"
        src.write_text("""flow Joint {
  use Test.Price as X finish Final
  accept X.Desk.Open
  check possible(finished)
}
""")
        (folder / "price.fox").write_text(f"""module Test.Price
key Job
type Level = Int[0..2]
source Desk = Open(rate: Level, units: Level)
sink Queue = Issue | Hold
process Price by Job {{
  state Final
  start Desk.Open(rate, units) {{
    when rate == 2 and units == 1 -> Final emit Queue.{action}
    else -> Final
  }}
  otherwise reject Closed
}}
contracts complete otherwise reject Closed
contract Matched {{
  in fresh on Desk.Open when event.rate == 2 and event.units == 1
  must commit Final requests exactly [Queue.{action}]
}}
contract Other {{
  in fresh on Desk.Open when event.rate != 2 or event.units != 1
  must commit Final requests exactly []
}}
""")
        sources.append(src)
    compare(*sources, code=3)
    trace = witness(*sources, "work", exact=True)
    assert trace["steps"][0]["event"]["fields"] == {"rate": 2, "units": 1}


def shared_capacity(tmp):
    # A concrete offer keeps the public input finite. The second case
    # distinguishes versions which agree for a single order.
    versions = []
    for count in (1, 2):
        folder = tmp / f"shop{count}"
        shutil.copytree(examples / "dispatch", folder)
        flow = folder / "flow.fox"
        text = flow.read_text().split("  check 2 cases")[0]
        text = text.replace("capacity Bench 1", f"capacity Bench {count}")
        for event in ["Sale.Store.Purchase", "Pack.Warehouse.Packed"]:
            text = text.replace("accept " + event, f'offer {event}(parcel = "X")')
        flow.write_text(text+"  check 2 cases possible(Pack.Waiting[1])\n}\n")
        versions.append(flow)
    first, second = versions
    ok = compare(first, first, 0, exact=True)
    assert [row["cases"] for row in ok["checks"]] == [1, 2]
    print("capacity", ok["checks"])
    assert witness(first, second, "decision", exact=True)["cases"] == 2
    second.write_text(second.read_text().split("  check 2 cases")[0]+"}\n")
    assert "population sizes" in compare(first, second, 3, exact=True)["reason"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        deadline(folder)
        rights(folder)
        capacity(folder)
        nested(folder)
        timed_flow(folder)
        tied(folder)
        beyond_limit(folder)
        exact_controls(folder)
        symbolic(folder)
        joint_fields(folder)
        shared_capacity(folder)
