"""Only supplied, attributed facts can narrow an automatically generated interview."""
from itertools import product
import json
from pathlib import Path
import tempfile

from checkpoints import call, run

guide = Path("scientific-guide/uncertainty")
examples = Path("docs/examples")


def ask(files, panel=None, code=0, auto=True):
    flags = ["--auto"] if auto else []
    if panel is not None:
        flags.extend(["--input", "-"])
    out = json.loads(call("ask", "--json", *flags, *files, rows=panel or [], code=code))
    if code == 0:
        assert out["certified"] is False
    return out


def known(q, ref="meeting", **facts):
    return dict(request=q, confirmed=facts, provenance=dict(kind="client", ref=ref))


def assessment(tmp):
    source = (guide / "cases/assessment.fox").read_text()
    files = []
    for missing, work in product(["MissingCitation", "Refer"], ["Publish", "Archive"]):
        f = tmp / f"{missing}{work}.fox"
        f.write_text(source.replace("MissingCitation", missing).replace("Summary.Publish", "Summary."+work))
        files.append(f)
    names = list(map(str, files))
    question = ask(files)
    assert question["survivors"] == names and question["evidence"] == []
    assert question["evidenceComparison"] == dict(baseline=names[0], candidates=names[1:], changes=[], bySource=[])
    assert question["worstCaseQuestions"] == 2 and len(question["generated"]) == 2
    assert question["suggestedFact"] in ("reason", "requestPorts")
    assert "inputLine" not in question and question["generatedBy"] in question["generated"]
    requests = [r["request"] for r in question["generated"]]
    no, yes = sorted(requests, key=lambda req: req["event"]["fields"]["cited"])
    for item in question["generated"]:
        assert "observed" not in item and "confirmed" not in item
        replies = [json.loads(call("decide", f, "--input", "-", rows=[item["request"]])) for f in files]
        a, b = [names.index(f) for f in item["files"]]
        assert replies[a] != replies[b]
    claim = dict(requirement="Every decision must be appealable.",
                 provenance=dict(kind="client", ref="minutes-1"))
    panel = [claim, known(yes, decision="commit")]
    assert ask(files, panel)["survivors"] == names
    panel.append(known(no, "minutes-2", reason="MissingCitation"))
    second = ask(files, panel)
    assert second["survivors"] == names[:2] and second["inputLine"] == 2
    assert second["suggestedFact"] == "requestPorts"
    assert second["worstCaseQuestions"] == 1
    assert [v["suggestedAnswer"] for v in second["possibleReplies"]] == [
        dict(requestPorts=["Summary.Publish"]), dict(requestPorts=["Summary.Archive"])]
    panel.append(known(yes, "minutes-3", hasRequest="Summary.Publish"))
    done = ask(files, panel)
    assert done["survivors"] == names[:1] and done["status"] == "one_remaining"
    assert done["unverifiedRequirements"] == [dict(claim, line=1)]
    assert done["observations"] == 3 and not done["generated"]
    panel.append(dict(known(no, reason="Refer"), provenance=dict(kind="log", ref="run-4")))
    out = ask(files, panel, 1)
    assert out["conflictLines"] == [3, 5] and out["status"] == "contradiction"
    assert [(c["line"], c["candidate"]) for c in out["evidenceComparison"]["changes"]] == [
        (3, names[2]), (3, names[3]), (4, names[1]), (4, names[3]), (5, names[2]), (5, names[3])]
    assert [v["provenance"]["ref"] for v in out["evidence"] if v["line"] in out["conflictLines"]] == [
        "minutes-2", "run-4"]
    for ports in ([], ["Summary.Publish"] * 2):
        assert ask(files, [known(yes, requestPorts=ports)], 1)["status"] == "contradiction"
    for row in [known(yes), known(yes, state=True), known(yes, requests=[]),
                known(yes, finished=True), known(yes, decision="commit", reason="X"),
                known(yes, requestPorts=[42]), known(yes, hasRequest=""), known(yes, wakeInMs=-1),
                dict(request=no, confirmed={"reason": "Refer"}),
                dict(panel[1], provenance=dict(kind="guess", ref="x")),
                dict(panel[1], provenance=dict(kind="log", ref="  ")),
                dict(panel[1], observed={}), dict(claim, request=yes)]:
        assert ask(files, [row], 1)["status"] == "failed", row
    print("Two generated probes. Confirmations narrow 4 to 2 to 1. Conflict traced to lines 3 and 5.")


def traceability(tmp):
    old = guide / "cases/assessment.fox"
    new = tmp / "reassigned.fox"
    new.write_text(old.read_text().replace("Scored", "Filed").replace("Summary.Publish", "Summary.Archive"))
    q = dict(state="fresh", event=dict(port="Panel.Score", fields=dict(value=1, cited=True)))
    reply = json.loads(call("decide", old, "--input", "-", rows=[q]))
    client = known(q, "meeting 2", state="Scored", decision="commit")
    logged = dict(request=q, confirmed=dict(requestPorts=["Summary.Archive"]),
                  provenance=dict(kind="log", ref="run 7"))
    mixed = known(q, "meeting 3", state="Scored", hasRequest="Summary.Archive")
    whole = dict(request=q, observed=reply)
    pending = dict(requirement="Retain the assessment", provenance=client["provenance"])
    panel = [pending, dict(request=q), client, logged, mixed, whole]

    # Every eliminated alternative still gets a comparison. The returned
    # conflict does not in general contain every changed fact.
    out = ask([old, new], panel, 1)
    assert out["status"] == "contradiction" and not out["survivors"]
    assert out["unverifiedRequirements"] == [dict(pending, line=1)]
    assert out["observations"] == 4 and len(out["conflictLines"]) < 4
    expected = []
    for line, before, after, lost, gained in [
        (3, True, False, ["state"], []),
        (4, False, True, [], ["requestPorts"]),
        (5, False, False, ["state"], ["hasRequest"]),
        (6, True, False, ["observed"], []),
    ]:
        expected.append(dict(candidate=str(new), line=line, provenance=panel[line-1].get("provenance"),
                             matchedBefore=before, matchedAfter=after, lost=lost, gained=gained))
    comparison = out["evidenceComparison"]
    assert comparison["changes"] == expected
    assert (comparison["baseline"], comparison["candidates"]) == (str(old), [str(new)])
    assert [g["lines"] for g in comparison["bySource"]] == [[3], [4], [5], [6]]
    assert comparison["bySource"][2]["candidates"][1] == dict(
        candidate=str(new), unmatchedLines=[5], lostLines=[5], gainedLines=[5])

    # Same reference in a log and a meeting. Keep a remaining disagreement
    # visible even if both candidates get it wrong. No unattributed grouping.
    shared = [client, known(q, "meeting 2", state="Filed"), known(q, "meeting 2", state="Pending"),
              dict(logged, provenance=dict(kind="log", ref="meeting 2")), whole, whole]
    grouped = ask([old, new], shared, 1, auto=False)["evidenceComparison"]["bySource"]
    meeting, log, first, second = grouped
    assert meeting["provenance"] == client["provenance"] and meeting["lines"] == [1, 2, 3]
    assert meeting["candidates"] == [
        dict(candidate=str(old), unmatchedLines=[2, 3], lostLines=[], gainedLines=[]),
        dict(candidate=str(new), unmatchedLines=[1, 3], lostLines=[1], gainedLines=[2])]
    assert log["lines"] == [4] and log["provenance"] == shared[3]["provenance"]
    assert log["candidates"][1]["unmatchedLines"] == [] and log["candidates"][1]["gainedLines"] == [4]
    assert first["provenance"] is None and second["provenance"] is None
    assert first["lines"] == [5] and second["lines"] == [6]
    swapped = ask([new, old], panel, 1, auto=False)["evidenceComparison"]["changes"]
    assert swapped == [dict(c, candidate=str(old), lost=c["gained"], gained=c["lost"],
                            matchedBefore=c["matchedAfter"], matchedAfter=c["matchedBefore"]) for c in expected]
    assert not ask([old, new], [known(q, decision="commit")])["evidenceComparison"]["changes"]

    # Blank lines count as input positions. The report keeps full replies
    # atomic even when the state and ordered work both change.
    source = tmp / "trace.jsonl"
    source.write_text("\n" + json.dumps(dict(whole, provenance=logged["provenance"])) + "\n")
    item, = json.loads(call("ask", "--json", "--input", source, old, new))["evidenceComparison"]["changes"]
    assert item == dict(expected[-1], line=2, provenance=logged["provenance"])
    result = call("ask", "--input", source, old, new)
    assert 'Line 2 (log "run 7")' in result and f'{new} stopped matching observed' in result
    print("Lost and gained facts survive contradictions, swapped baselines and partial evidence.")


def journal(tmp):
    old = examples / "printing.fox"
    new = tmp / "journal.fox"
    # Remove all example histories so discovery must construct the prefix.
    bare = tmp / "original.fox"
    core = old.read_text().split("history Recount")[0]
    bare.write_text(core)
    new.write_text(core.replace("correct by Press", "correct by Desk"))
    diff = json.loads(call("diff", "--json", bare, new, code=1))
    trace = diff["changes"][0]
    assert trace["kind"] == "journal_trace" and diff["sharedRouteDecisions"] == "same"
    question = ask([bare, new])
    req = trace["probe"]["request"]
    assert question["request"] == req and req["event"]["port"] == "correct"
    assert req["event"]["fields"]["receipt"] == req["history"][1]["id"]
    assert len(req["history"]) == req["revision"] == 2
    assert trace["beforeReply"]["decision"] == "commit"
    assert trace["afterReply"]["reason"] == "Unauthorized"
    for side, policy in [("before", bare), ("after", new)]:
        plan = tmp / (side+".turn")
        plan.write_text(call("pack", policy))
        history = []
        for post in req["history"]:
            reply, = run(plan, dict(post, history=history))
            history = reply["history"]
        assert history == req["history"]
        replay = dict(history=history, **history[-1])
        conflict = dict(replay, revision=2)
        duplicate, reused, actual = run(plan, replay, conflict, req)
        assert duplicate["reason"] == "Duplicate" and reused["reason"] == "ConflictingId"
        assert actual == trace[side+"Reply"]
    yes = known(req, reason="Unauthorized")
    assert ask([bare, new], [yes])["survivors"] == [str(new)]
    exact = json.loads(call("diff", "--exact", "--json", bare, new, code=1))
    assert exact["changes"][0]["probe"] == trace["probe"] and exact["method"] == "bounded replay"
    new.write_text(core.replace("contract FinishJob", "contract FinalJob"))
    proof = json.loads(call("diff", "--exact", "--json", bare, new))
    assert proof["method"] == "journal decision agreement" and not proof["contractsCompared"]
    changes = json.loads(call("diff", "--json", bare, new, code=1))["changes"]
    assert any(c["kind"] == "requirement" for c in changes)
    assert not any(c["kind"] == "journal_search" for c in changes)
    assert ask([bare, new], code=3)["generated"] == []
    print("Journal authority distinguished after a shared two-post history without written examples.")


def other(tmp):
    a = examples / "limit.fox"
    b = tmp / "b.fox"
    b.write_text(a.read_text().replace("< 5000", "<= 5000").replace(">= 5000", "> 5000"))
    question = ask([a, b])
    assert question["suggestedFact"] == "state" and question["request"]["event"]["fields"]["amount"] == 5000
    b.write_text(a.read_text())
    tied = ask([a, b], code=3)
    assert tied["status"] == "indistinguishable" and len(tied["unresolvedPairs"]) == 1
    a = examples / "handoff.fox"
    b.write_text(a.read_text().replace("5min", "6min"))
    assert ask([a, b])["status"] == "ask"
    a = guide / "editions/Original.fox"
    (tmp / "pass.fox").write_text((a.parent / "pass.fox").read_text())
    b.write_text(a.read_text().replace("Seats 3", "Seats 2"))
    question = ask([a, b])
    q = question["request"]
    assert len(q["history"]) == 5 and q["cases"] == 3
    assert question["generatedBy"]["steps"] == q["history"] + [
        {k: q[k] for k in ("case", "afterMs", "event")}]
    assert ask([a, b], [known(q, decision="blocked")])["survivors"] == [str(b)]
    assert len(ask([a, b], [known(q, finished=False)])["survivors"]) == 2
    print("Numeric, timed, indistinguishable and linked cases checked.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        assessment(Path(folder))
        traceability(Path(folder))
        other(Path(folder))
        journal(Path(folder))
