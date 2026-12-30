"""End-to-end tests for uncertain clocks and finite policy comparisons."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

cli = sys.argv[1]
examples = Path("docs/examples")


def call(*args, rows=(), code=0):
    p = subprocess.run([cli, *args], input="".join(json.dumps(r) + "\n" for r in rows),
                       capture_output=True, timeout=120, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout[:500], p.stderr[:500])
    return p.stdout


def window(lo, hi):
    return {"min": lo, "max": hi}


def clocks(tmp):
    source = examples / "deadline.fox"
    plan = tmp / "deadline.turn"
    plan.write_text(call("pack", source))
    info = json.loads(call("check", "--json", source))
    assert info["timers"] == [dict(state="Waiting", origin="stage entry",
                                   lastOnTimeMs=300000, firstExpiredMs=300001)]
    event = {"port": "Agent.Ready", "fields": {"attempt": 2}}
    rows = []
    comparisons = []
    ticks = [0, 1, 299998, 299999, 300000, 300001, 300002, 10**31]
    for e, attempt in product(["wake", "Desk.Retry", event], [1, 2]):
        frame = dict(state="Waiting", fields={"attempt": attempt}, event=e)
        exact = len(rows)
        rows.extend(dict(frame, ageMs=t) for t in ticks)
        for i, t in enumerate(ticks):
            for j in range(i, len(ticks)):
                comparisons.append((len(rows), exact+i, exact+j, t <= 300000 < ticks[j]))
                rows.append(dict(frame, ageRangeMs=window(t, ticks[j])))
    invalid = len(rows)
    rows += [dict(frame, ageRangeMs=b) for b in [None, {}, {"min": 0}, window(1, 0),
             window(-1, 2), window(0, 0.1), window(False, 2), dict(window(0, 1), ms=0)]]
    rows += [dict(frame, ageRangeMs=window(0, 1), ageMs=0),
             dict(state="fresh", event="Desk.Ask", ageRangeMs=window(0, 1))]
    actual = [json.loads(s) for s in call("run", plan, rows=rows, code=1).splitlines()]
    assert len(actual) == len(rows) and all("error" in r for r in actual[invalid:])
    for index, lo, hi, crosses in comparisons:
        row = actual[index]
        if crosses:
            assert set(row) == {"error"} and row["error"].startswith("inconclusive:")
            continue
        answers = actual[lo:hi+1]
        age = [r["ageMs"] for r in answers]
        delay = [r["wakeInMs"] for r in answers]
        assert row["ageRangeMs"] == window(min(age), max(age))
        expected = None if delay[0] is None else window(min(delay), max(delay))
        assert row["wakeInRangeMs"] == expected
        for r in answers:
            assert dict(row, ageMs=r["ageMs"], wakeInMs=r["wakeInMs"]) == dict(
                r, ageRangeMs=row["ageRangeMs"], wakeInRangeMs=expected)
        assert not {"ageMs", "wakeInMs"}.intersection(row)
    frame.update(event="Desk.Retry")
    probe = dict(frame, ageRangeMs=window(300000, 300001))
    error = json.loads(call("decide", "--json", source, "--input", "-", rows=[probe], code=3))
    assert error["status"] == "inconclusive" and "requests" not in error
    late = dict(frame, ageRangeMs=window(300001, 300010))
    reply = json.loads(call("decide", "--explain", source, "--input", "-", rows=[late]))
    assert reply["explanations"][0]["ageRangeMs"] == late["ageRangeMs"]
    assert reply["decision"] == "reject" and reply["ageRangeMs"] == window(0, 0)
    assert [r["port"] for r in reply["requests"]] == ["AI.Cancel", "People.Assign"]
    print(len(comparisons), "intervals, including crossings, compared against exact turns")


def ask(files, rows, code=0):
    return json.loads(call("ask", "--json", "--input", "-", *files, rows=rows, code=code))


def changes(a, b):
    return json.loads(call("diff", "--json", a, b, code=1))["changes"]


def variants(tmp, original, old, new):
    copy = tmp / original.name
    text = original.read_text()
    assert old in text
    copy.write_text(text.replace(old, new))
    return [original, copy]


def panel(tmp):
    files, rows = [], []
    for value in (4000, 5000, 6000, 7000):
        policy = tmp / f"{value}.fox"
        policy.write_text((examples / "limit.fox").read_text()
                          .replace("5000 ->", f"{value} ->").replace("5000\n", f"{value}\n"))
        files.append(policy)
        rows.append(dict(request=dict(state="fresh", event=dict(port="Desk.Request", fields=dict(amount=value)))))
    first = ask(files, rows)
    assert first["inputLine"] == 2 and first["worstCaseQuestions"] == 2
    assert first["indistinguishable"] == [] and first["certified"] is False
    for option in first["possibleReplies"]:
        assert option["worstCaseRemaining"] == 1
        obs = dict(rows[1], observed=option["reply"])
        second = ask(files, [obs, *rows])
        assert second["survivors"] == option["files"] and second["worstCaseQuestions"] == 1
        for last in second["possibleReplies"]:
            truth = dict(request=second["request"], observed=last["reply"])
            done = ask(files, [obs, truth])
            assert done["status"] == "one_remaining" and done["survivors"] == last["files"]
            reply = call("decide", last["files"][0], "--input", "-", rows=[truth["request"]])
            assert json.loads(reply) == truth["observed"]
    logs = [dict(rows[1], observed=o["reply"]) for o in first["possibleReplies"]]
    conflict = ask(files, [rows[0], logs[0], logs[0], logs[1]], 1)
    assert conflict["status"] == "contradiction" and conflict["conflictLines"] == [3, 4]
    tie = ask(files, rows[:1])
    assert tie["indistinguishable"] == [[str(f) for f in files[1:]]]
    for bad in ([], [dict(rows[0], observed=None)], [dict(rows[0], note=0)],
                [dict(rows[0], observed=dict(decision="commit", requests=[]))],
                [dict(rows[0], observed=dict(logs[0]["observed"], exitCode=0))],
                [dict(request=dict(state="fresh", event="Desk.Missing"))]):
        assert ask(files[:2], bad, 1)["status"] == "failed"
    assert ask(files[:2], rows*33, 3)["status"] == "inconclusive"
    assert ask(files*2, rows, 2)["status"] == "invalid"
    assert ask([f"{i}.fox" for i in range(9)], rows, 3)["status"] == "inconclusive"
    print("All adaptive paths, conflicting answers, invalid probes and limits checked")


def prompts(tmp):
    policies = variants(tmp, Path("runtime/examples/expenses.fox"), ">= 10000", ">= 20000")
    lost = next(c for c in changes(*policies) if c["kind"] == "scope_lost")
    assert lost["beforeReply"] == lost["afterReply"] and not lost["replyChanged"]
    assert ask(policies, [lost["probe"]], 3)["status"] == "indistinguishable"
    policies = variants(tmp, Path("runtime/examples/expenses.fox"), " 5000 ", " 6000 ")
    path = policies[1]
    path.write_text(path.read_text().replace(" 5000\n", " 6000\n"))
    trace = next(c for c in changes(*policies) if c["kind"] == "work_trace")
    assert len(trace["steps"]) == 1 and not trace["steps"][0]["fellThrough"]
    assert 5000 <= trace["steps"][0]["event"]["fields"]["amount"] < 6000
    policies = variants(tmp, examples / "handoff.fox", "5min", "6min")
    timer = next(c for c in changes(*policies) if c["kind"] == "deadline")
    assert timer["firstExpiryDifferenceMs"] == timer["probe"]["request"]["ageMs"] == 300001
    assert timer["beforeReply"]["decision"] == "commit" and timer["afterReply"]["decision"] == "idle"
    answer = ask(policies, [timer["probe"]])
    assert [r["reply"] for r in answer["possibleReplies"]] == [timer["beforeReply"], timer["afterReply"]]
    third = tmp / "seven.fox"
    third.write_text(policies[0].read_text().replace("5min", "7min"))
    idle = dict(request=dict(state="Waiting", event="wake", ageMs=0))
    three = ask([*policies, third], [idle])
    options = three["possibleReplies"]
    assert three["worstCaseQuestions"] == 1 and len(options) == 3
    assert {o["reply"]["decision"] for o in options} == {"idle"}
    assert {o["reply"]["wakeInMs"] for o in options} == {300001, 360001, 420001}
    # A full refusal is valid evidence even if the first candidate commits.
    late = dict(request=dict(state="Waiting", event="AI.Answer", ageMs=300001))
    reverse = policies[::-1]
    result = ask(reverse, [late])
    refusal = result["possibleReplies"][1]["reply"]
    assert refusal["decision"] == "reject" and refusal["requests"]
    match = ask(reverse, [dict(late, observed=refusal)])
    assert match["survivors"] == [str(policies[0])]
    unclear = dict(state="Waiting", ageRangeMs=window(300000, 300001), event="wake")
    assert ask(policies, [dict(request=unclear)], 3)["status"] == "inconclusive"
    policies = variants(tmp, examples / "limit.fox", "commit Auto", "commit Review")
    # Change an implementation and its contract together.
    path = policies[1]
    path.write_text(path.read_text().replace("-> Auto", "-> Review")
                    .replace("else -> Review", "else -> Auto")
                    .replace(">= 5000\n  must commit Review", ">= 5000\n  must commit Auto"))
    lost = next(c for c in changes(*policies) if c["kind"] == "permission_lost")
    assert lost["permittedAnswer"] == lost["before"] and not lost["alsoBlockedBy"]
    assert ask(policies, [lost["probe"]])["status"] == "ask"
    journal = variants(tmp, examples / "printing.fox", "WrongJob", "OtherJob")
    start = dict(history=[], id="start", revision=0,
                 event=dict(port="Desk.Start", fields=dict(job="J", total=12)))
    assert ask(journal, [dict(request=start)], 3)["status"] == "indistinguishable"
    flow = examples / "review/release.fox"
    legacy = tmp / "old.turn"
    legacy.write_text(call("pack", flow).replace("vowfox.turn/3", "vowfox.turn/2", 1))
    refused = subprocess.run([cli, "run", "--ready", legacy], input="", text=True,
                             capture_output=True, timeout=30)
    assert refused.returncode == 2 and not refused.stdout and "repack" in refused.stderr
    paths = [flow, flow.resolve()]
    draft = dict(cases=1, case=1, afterMs=0, history=[],
                 event=dict(port="Text.Editorial.Desk.Submit", fields=dict(document="R7")))
    assert ask(paths, [dict(request=draft)], 3)["status"] == "indistinguishable"
    print("Compared written promises, deadlines, actual permissions, a journal and a nested flow")


with tempfile.TemporaryDirectory() as folder:
    tmp = Path(folder)
    clocks(tmp)
    panel(tmp)
    prompts(tmp)
