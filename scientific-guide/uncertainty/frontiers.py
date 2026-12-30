"""Run from the repository root. All observations come from isolated local plans."""
from itertools import combinations, product
import json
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


def legacy(root):
    src = examples / "legacy.fox"
    revised = root / "revised.fox"
    revised.write_text(src.read_text().replace("value = quoted", "value = revised")
                       .replace("value = state.quoted", "value = state.revised"))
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
        for study in [correction, timers, legacy, interview, journal]:
            study(Path(d))
