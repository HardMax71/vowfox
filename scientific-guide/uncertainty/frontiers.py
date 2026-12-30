"""Run from the repository root. All observations come from isolated local plans."""
from itertools import combinations, product
import json
import shutil
from pathlib import Path
import subprocess
import tempfile

cli = Path(".lake/build/bin/vowfox")
examples = Path(__file__).parent / "cases"


def call(*args, rows=(), code=0):
    p = subprocess.run([cli, *args], input="".join(json.dumps(r)+"\n" for r in rows),
                       capture_output=True, timeout=120, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout[:500], p.stderr[:500])
    return p.stdout


def pack(src, root):
    out = root / (src.stem + ".turn")
    out.write_text(call("pack", src))
    return out


def run(plan, rows):
    replies = list(map(json.loads, call("run", plan, rows=rows).splitlines()))
    assert len(rows) == len(replies)
    return replies


def request(name, state="fresh", saved=None, **fields):
    return dict(state=state, fields=saved or {}, event=dict(port=name, fields=fields))


def compare(a, b, changed):
    report = json.loads(call("diff", "--exact", "--json", a, b, code=int(changed)))
    assert report["status"] == ("changed" if changed else "equivalent")
    return report


def interview(root):
    # Two independent choices. No oracle for requirements is assumed.
    # An owner may confirm the decision without confirming its reason or work.
    src = (examples / "assessment.fox").read_text()
    candidates = []
    for missing, work in product(["MissingCitation", "Refer"], ["Publish", "Archive"]):
        source = root / f"{missing}{work}.fox"
        source.write_text(src.replace("MissingCitation", missing).replace("Summary.Publish", "Summary."+work))
        candidates.append(source)
    questions = []
    for a, b in combinations(candidates, 2):
        change, = compare(a, b, True)["changes"]
        q = change["probe"]
        if q not in questions:
            questions.append(q)
    assert len(questions) == 2
    table = [run(pack(source, root), [q["request"] for q in questions]) for source in candidates]
    assert len({tuple(r["decision"] for r in row) for row in table}) == 1
    # Keep a separate filter as an oracle for partial confirmations.
    result = json.loads(call("ask", "--json", "--input", "-", *candidates, rows=questions))
    assert result["worstCaseQuestions"] == 2
    yes = next(i for i, q in enumerate(questions) if q["request"]["event"]["fields"]["cited"])
    no = 1 - yes
    def survivors(confirmed):
        return [i for i, row in enumerate(table)
                if all(row[q].get(k) == v for q, k, v in confirmed)]
    facts = [(yes, "decision", "commit")]
    assert len(survivors(facts)) == 4
    facts.append((no, "reason", "MissingCitation"))
    assert len(survivors(facts)) == 2
    facts.append((yes, "requests", table[0][yes]["requests"]))
    assert survivors(facts) == [0]
    assert not survivors(facts + [(no, "reason", "Refer")])
    auto = json.loads(call("ask", "--json", "--auto", *candidates))
    assert len(auto["generated"]) == 2 and auto["worstCaseQuestions"] == 2
    panel = []
    for i, (q, field, value) in enumerate(facts + [(no, "reason", "Refer")], 1):
        # The independent oracle also checks the payload. On this fixed
        # input only the port varies between successful candidates.
        if field == "requests":
            field, value = "requestPorts", [req["port"] for req in value]
        panel.append(dict(questions[q], confirmed={field: value},
                          provenance=dict(kind="client", ref=f"synthetic-{i}")))
        result = json.loads(call("ask", "--json", "--auto", "--input", "-", *candidates,
                                 rows=panel, code=int(i == 4)))
        expected = survivors((facts + [(no, "reason", "Refer")])[:i])
        assert result["survivors"] == [str(candidates[j]) for j in expected]
    assert result["conflictLines"] == [2, 4]
    print("Assessment: 6 pair comparisons, 2 distinct probes, survivors 4 -> 2 -> 1 -> 0")


def correction(root):
    src = examples / "correction.fox"
    policy = pack(src, root)
    inputs = list(product(["Small", "Middle", "Large"], [False, True], [False, True]))
    states = run(policy, [request("Reviewer.Classify", band=b, withinLimit=w, deliberate=d)
                          for b, w, d in inputs])
    choices = run(policy, [request(action, r["state"]) for r in states
                           for action in ["Owner.Adjust", "Owner.Notify"]])
    for i, (band, within, deliberate) in enumerate(inputs):
        allowed = not deliberate and (band == "Small" or (band == "Middle" and within))
        adjust, notify = choices[2*i:2*i+2]
        assert (adjust["decision"] == "commit") == allowed
        assert notify["decision"] == "commit"
    # Same amount band and threshold flag. Removing the deliberate flag
    # hides three pairs of histories with different rights.
    pairs = sum(a["state"] != b["state"] for a, b in zip(states[::2], states[1::2]))
    assert pairs == 3
    assert compare(src, src, False)["checks"] == [dict(states=4, transitions=60)]
    print("Correction: 12 classifications, 24 follow-ups, 3 unsafe mergers")


def timers(root):
    src = examples / "clarification.fox"
    plan = pack(src, root)
    state, fields = "fresh", {}
    for port, values, expected in [
        ("Desk.Open", {}, "Schedule.Arm"), ("Desk.Clarify", {}, "Schedule.Cancel"),
        ("Desk.Resume", {}, "Schedule.Arm"), ("Calendar.Due", {"version": 0}, "StaleTimer"),
        ("Desk.Clarify", {}, "AlreadyUsed"), ("Calendar.Due", {"version": 1}, "Office.Escalate"),
    ]:
        r, = run(plan, [request(port, state, fields, **values)])
        if r["decision"] == "commit":
            assert [w["port"] for w in r["requests"]] == [expected]
            if expected.startswith("Schedule."):
                assert r["requests"][0]["fields"]["version"] == int(port == "Desk.Resume")
        else:
            assert r["reason"] == expected and not r["requests"] and r["fields"] == fields
        state, fields = r["state"], r["fields"]
    assert compare(src, src, False)["checks"] == [dict(states=5, transitions=30)]
    print("Clarification: old timer and repeated pause rejected, current timer escalated")


def journal(root):
    # Swap the correction authority and its own history expectations. The
    # independently held-out probe retains each original actor and receipt.
    original = Path("docs/examples/printing.fox")
    edited = root / "authority.fox"
    def switch(line):
        if "correct " not in line:
            return line
        return line.replace("by Press", "by Desk") if "by Press" in line else line.replace("by Desk", "by Press")
    edited.write_text("".join(map(switch, original.read_text().splitlines(keepends=True))))
    def command(uid, rev, port, **fields):
        return dict(id=uid, revision=rev, event=dict(port=port, fields=fields))
    start = command("open", 0, "Desk.Start", job="J", total=12)
    receipt = command("r", 1, "Press.Count", job="J", left=8)
    history = [start, receipt]
    def edit(actor):
        return dict(history=history, **command("fix", 2, "correct", actor=actor, receipt="r", amount=2))
    panel = [dict(history=[], **start), dict(history=[start], **receipt),
             dict(history=history, **receipt),
             dict(history=history, **command("r", 1, "Press.Count", job="J", left=9)),
             edit("Press"), edit("Desk")]
    old, new = (run(pack(src, root), panel) for src in [original, edited])
    assert old[:4] == new[:4]
    assert [row["reason"] for row in old[2:4]] == ["Duplicate", "ConflictingId"]
    assert old[4]["decision"] == new[5]["decision"] == "commit"
    assert old[5]["reason"] == new[4]["reason"] == "Unauthorized"
    answer = json.loads(call("ask", "--json", "--input", "-", original, edited,
                             rows=[dict(request=r) for r in panel]))
    assert answer["inputLine"] in (5, 6) and answer["worstCaseQuestions"] == 1
    print("Journal: four identical replies, two authority differences, one question")


def journal_rewrite(root):
    # All rows have the same record, revision and complete credit list.
    # Only the commands accepted under the five amendment IDs vary.
    before = Path("docs/examples/printing.fox")
    after = root / "rewrite.fox"
    after.write_text(before.read_text().replace("Produce", "Fulfil")
                     .replace("when event.left < left", "when not (event.left >= left)")
                     .replace("left = event.left)", "left = event.left + 0)"))
    result = json.loads(call("diff", "--exact", "--json", before, after))
    assert result["method"] == "journal decision agreement"
    check, = result["checks"]
    assert check["cells"] == 4 and check["outputCells"] == 1
    plans = [pack(src, root) for src in (before, after)]

    def command(uid, rev, port, **fields):
        return dict(id=uid, revision=rev, event=dict(port=port, fields=fields))

    def adjustment(i, amount):
        return command(f"a{i}", i, "amend", actor="Desk", amount=amount)

    receipt = command("r", 1, "Press.Count", job="J", left=8)
    histories = []
    for choices in product((15, 16), repeat=5):
        h = [command("open", 0, "Desk.Start", job="J", total=12), receipt]
        for amount in choices:
            h.extend([adjustment(len(h), amount), adjustment(len(h)+1, 12)])
        histories.append(h)
    names = [f"job-{i}" for i in range(len(histories))]
    seeds = [dict(scope=dict(caseId=name, edition="1"), history=h[:-1], **h[-1])
             for name, h in zip(names, histories, strict=True)]
    saved = run(plans[0], seeds)
    rows = [dict(caseId=name, revision=12, saved=r.pop("checkpoint"))
            for name, r in zip(names, saved, strict=True)]
    assert all(r == saved[0] for r in saved)
    assert len({r["saved"]["data"] for r in rows}) == len(histories)
    batch = dict(rows=rows, edition=1)
    raw = dict(roster=names, reviewed=batch, current=batch, targetEdition=2)
    approved = json.loads(call("migrate", "--json", "--review", "-", before, after, rows=[raw]))
    assert approved["status"] == "eligible" and not approved["installed"]
    replacement = approved["replacement"]["rows"]
    assert [r["saved"]["data"] for r in replacement] == [r["saved"]["data"] for r in rows]
    assert len(approved["checks"]) == len(rows)

    probes = [adjustment(i, 15) for i in range(2, 12, 2)] + [
        receipt, command("r", 1, "Press.Count", job="J", left=7),
        command("fix", 12, "correct", actor="Press", receipt="r", amount=2)]
    # The first seven calls are refusals. Only the correction moves the cut.
    requests = [dict(history=h, **q) for h in histories for q in probes]
    cold = run(plans[0], requests)
    assert cold == run(plans[1], requests)
    outcomes = [r.get("reason", r["decision"]) for r in cold]
    assert outcomes.count("Duplicate") == outcomes.count("ConflictingId") == 112
    assert outcomes.count("commit") == 32
    for r in cold:
        r.pop("history")
    for plan, holds in zip(plans, [rows, replacement], strict=True):
        calls = [dict(scope=dict(caseId=r["caseId"], edition=r["saved"]["edition"]),
                      checkpoint=r["saved"], **q) for r in holds for q in probes]
        replies = run(plan, calls)
        for reply, request in zip(replies, calls, strict=True):
            cp = reply.pop("checkpoint")
            if reply["decision"] == "reject":
                assert cp == request["checkpoint"]
            else:
                assert reply["credits"] == [dict(receipt="r", amount=2)] and reply["revision"] == 13
        assert replies == cold
    print("Journal rewrite: 32 equal balances, 112 duplicates, 112 conflicts and 32 corrections "
          "agree under both replay and restart.")


def refund_cells(root):
    original = Path("docs/examples/limit.fox")
    equivalent = root / "through.fox"
    moved = root / "moved.fox"
    for policy, upper in [(equivalent, 4999), (moved, 5000)]:
        policy.write_text(original.read_text().replace("< 5000", f"<= {upper}")
                          .replace(">= 5000", f"> {upper}"))
    split = root / "split.fox"
    split.write_text(original.read_text().replace("when amount < 5000",
                                                 "when amount < 4999 or amount == 4999"))
    shifted = root / "shifted.fox"
    shifted.write_text(original.read_text().replace("when amount < 5000", "when amount + 73 < 5073"))
    shifted_move = root / "shifted_move.fox"
    shifted_move.write_text(moved.read_text().replace("when amount <= 5000", "when amount + 73 < 5074"))
    for src, total, kept in [(equivalent, 2, 2), (split, 8, 3), (shifted, 4, 2)]:
        check, = compare(original, src, False)["checks"]
        assert (check["booleanCells"], check["cells"]) == (total, kept)
    compare(shifted, shifted_move, True)
    plans = [pack(src, root) for src in (original, equivalent, split, shifted, moved, shifted_move)]
    changes = []
    for base in range(1, 50001, 2000):
        inputs = [request("Desk.Request", amount=n) for n in range(base, base+2000)]
        old, same, by_case, offset, other, offset_other = (run(plan, inputs) for plan in plans)
        assert old == same == by_case == offset
        assert other == offset_other
        changes.extend(n for n, (a, b) in enumerate(zip(old, other, strict=True), base) if a != b)
    assert changes == [5000]
    print("Refund: 300,000 complete replies. Three rewrites agree everywhere. Both moves differ only at 5,000.")


def substitution(root):
    # The caller always delivers X. Deliberately weaken the participant
    # and then relax that caller assumption, holding shared capacity fixed.
    overlay = examples.parent / "substitution"
    policies = []
    for side in ("original", "replacement"):
        folder = root / side
        shutil.copytree("docs/examples/dispatch", folder)
        flow = folder / "flow.fox"
        # Keep the small populations for an independent exhaustive count.
        flow.write_text((overlay / "flow.fox").read_text().split("  check 32 cases")[0] + "}\n")
        if side == "replacement":
            shutil.copyfile(overlay / "pack.fox", folder / "pack.fox")
        policies.append(flow)
    child = [f.parent / "pack.fox" for f in policies]
    assert json.loads(call("diff", "--json", *child, code=1))["sharedRouteDecisions"] == "different"
    agreement = compare(*policies, False)
    assert agreement["method"] == "child substitution"
    local, = agreement["checks"]
    assert local["localStates"] == 5 and local["localTransitions"] == 8
    for flow in policies:
        exhaustive = compare(flow, flow, False)
        assert exhaustive["method"] == "finite closure"
        assert [r["states"] for r in exhaustive["checks"]] == [3, 8]
    for flow in policies:
        text = flow.read_text().replace('  check possible(Pack.Waiting)',
                                        '  offer Pack.Warehouse.Packed(parcel = "Y")\n  check possible(Pack.Waiting)')
        flow.write_text(text)
    trace, = compare(*policies, True)["changes"]
    assert [s["event"]["fields"]["parcel"] for s in trace["steps"]] == ["X", "Y"]
    assert trace["steps"][-1]["beforeReply"]["decision"] == "blocked"
    assert trace["steps"][-1]["afterReply"]["requests"][0]["port"] == "Pack.Transport.Collect"
    for side, flow in zip(("before", "after"), policies):
        plan = pack(flow, flow.parent)
        replies = run(plan, [step[side+"Request"] for step in trace["steps"]])
        assert replies == [step[side+"Reply"] for step in trace["steps"]]
    print("Substitution: five local states cover graphs of three and eight populations. Y separates in two calls.")


def paired(root):
    overlay = examples.parent / "substitution"
    for entry, method in [("flow.fox", "child substitution"), ("via-relay.fox", "case closure")]:
        policies = []
        for side in ("original", "replacement"):
            folder = root / entry / side
            shutil.copytree(overlay / "paired", folder)
            if side == "replacement":
                shutil.copyfile(overlay / "pack.fox", folder / "pack.fox")
            flow = folder / entry
            flow.write_text(flow.read_text().replace("  check 32 cases",
                "  check 3 cases possible(Pack.Ready[3])\n  check 4 cases possible(Pack.Ready[4])\n  check 32 cases"))
            policies.append(flow)
        assert compare(*policies, False)["method"] == method
        plans = [pack(src, src.parent) for src in policies]
        # A purchase finishes its order. One canonical history per
        # labelled population suffices to exercise every outgoing edge.
        def purchase(i, k):
            return dict(case=i, afterMs=0, event=dict(port="Sale.Store.Purchase",
                                                     fields=dict(parcel=k, label=k)))
        count = 0
        for n in range(1, 5):
            rows = []
            for slots in product((None, "X", "Y"), repeat=n):
                history = [purchase(i, k) for i, k in enumerate(slots, 1) if k]
                for i, k in product(range(1, n+1), ("X", "Y")):
                    rows.append(dict(purchase(i, k), cases=n, history=history))
            left, right = [run(plan, rows) for plan in plans]
            assert left == right
            assert sum(r["decision"] == "commit" for r in left) == 2*n*3**(n-1)
            count += len(rows)
        assert count == 852
        print(f"{method} agrees on {count} public transitions across one to four orders.")


def revised_legacy(src):
    return src.replace("value = quoted", "value = revised").replace(
        "value = state.quoted", "value = state.revised")


def legacy(root):
    src = examples / "legacy.fox"
    revised = root / "revised.fox"
    revised.write_text(revised_legacy(src.read_text()))
    assert compare(src, revised, False)["checks"] == [dict(states=5, transitions=25)]
    review = json.loads(call("diff", "--json", src, revised, code=1))
    assert review["sharedRouteDecisions"] == "different"
    # An earlier intake permitted the two values to differ. Build all nine
    # live cases by real calls to that edition, before comparing destinations.
    earlier = root / "earlier.fox"
    earlier.write_text(src.read_text().replace("Start(quoted: Units)", "Start(quoted: Units, revised: Units)")
                       .replace("Start(quoted) -> Active(quoted, revised = quoted)",
                                "Start(quoted, revised) -> Active(quoted, revised)")
                       .replace("revised = event.quoted", "revised = event.revised"))
    active = run(pack(earlier, root), [request("Desk.Start", quoted=x, revised=y)
                                      for x, y in product(range(1, 4), repeat=2)])
    inputs = [request("Desk.Finish", r["state"], r["fields"]) for r in active]
    a, b = [run(pack(f, root), inputs) for f in [src, revised]]
    agree = [x["requests"] == y["requests"] for x, y in zip(a, b)]
    assert sum(agree) == 3 and not all(agree)
    print("Legacy: equivalent fresh runs, 6 of 9 earlier records disagree, whole proposal withheld")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        for study in [correction, timers, legacy, interview, journal, journal_rewrite, substitution, paired, refund_cells]:
            study(Path(d))
