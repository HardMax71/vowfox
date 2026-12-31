"""Cross-edition posts on common identifiers, including retired receipts."""
import json
from pathlib import Path
import tempfile

from checkpoints import call, run, start, count, edit, post
from comparison import compare
from review import population, review


def pack(source):
    path = source.with_suffix(".turn")
    path.write_text(call("pack", source))
    return path


def snapshot(plan, name, history):
    scope = dict(caseId=name, edition="1")
    reply, = run(plan, dict(history=history[:-1], scope=scope, **history[-1]))
    assert reply["decision"] == "commit" and reply["revision"] == len(history)
    return dict(caseId=name, revision=len(history), saved=reply["checkpoint"])


def resume(plan, checkpoint, *posts):
    scope = {k: checkpoint[k] for k in ("edition", "caseId")}
    return run(plan, *(dict(scope=scope, checkpoint=checkpoint, **p) for p in posts))


def roster(old, new):
    # Two distinct owners have identical books. Share the decision proof
    # but issue one scoped checkpoint per owner, in the current row order.
    before, after = pack(old), pack(new)
    a, b = [snapshot(before, name, [start, count]) for name in ("A", "B")]
    c = snapshot(before, "C", [start])
    raw = population([a, b, c])
    current = dict(edition=1, rows=[c, b, a])
    out = review(old, new, dict(raw, current=current))
    assert len(out["checks"]) == 2
    rows = out["replacement"]["rows"]
    assert [(r["caseId"], r["revision"]) for r in rows] == [("C", 1), ("B", 2), ("A", 2)]
    for row in rows:
        saved = row["saved"]
        assert saved["caseId"] == row["caseId"] and saved["edition"] == "2"
        result, = resume(after, saved, count)
        if row["caseId"] == "C":
            assert result["decision"] == "commit"
        else:
            assert result["reason"] == "Duplicate" and result["checkpoint"] == saved

    for invalid in ([c, b], [c, b, b], [c, b, dict(a, revision=3)],
                    [c, b, dict(a, saved=b["saved"])], [c, b, snapshot(before, "A", [start])]):
        held = review(old, new, dict(raw, current=dict(current, rows=invalid)), 1)
        assert not ({"checkpoint", "checks", "replacement", "saved"} & held.keys()), held
        assert "vowfox.journal/1" not in json.dumps(held)
    print("Three owners share two proofs. Missing, duplicate, stale and swapped rows block every replacement.")


def agreements(old, new):
    evidence = compare(old, new, 0, exact=True)
    check, = evidence["checks"]
    assert check["method"] == "journal decision agreement"
    assert check["authorities"] == {"correct": "Press", "reverse": "Press", "amend": "Desk"}
    assert check["progress"] == "Press.Count" and check["pending"] == ["Printing"]
    assert check["routes"] == 9 and check["cells"] == 4 and check["outputCells"] == 1
    assert "stateLimit" not in evidence and not evidence["contractsCompared"]
    plans = [pack(old), pack(new)]
    # Same case fields, revision, receipt name and credit. The accepted
    # adjustment differs. A retry of that exact ID tells these rows apart.
    histories = []
    for amount in (15, 16):
        up = post("a", 2, "amend", actor="Desk", amount=amount)
        back = post("b", 3, "amend", actor="Desk", amount=12)
        histories.append([start, count, up, back])
    rows = [snapshot(plans[0], name, history) for name, history in zip("AB", histories)]
    out = review(old, new, population(rows))
    assert out["checks"] == [check, check]
    # Two snapshots can agree on all visible fields and even the
    # revision unchanged. Approval must still bind the reviewed commands.
    changed = snapshot(plans[0], "A", histories[1])
    stale = dict(population(rows), current=dict(edition=1, rows=[changed, rows[1]]))
    assert "stale" in review(old, new, stale, 1)["reason"]
    for i, (row, replacement) in enumerate(zip(rows, out["replacement"]["rows"], strict=True)):
        history = histories[i].copy()
        checkpoints = [row["saved"], replacement["saved"]]
        fix = dict(edit, revision=4)
        reverse = post("undo", 5, "reverse", actor="Press", receipt="r")
        sequence = [
            (histories[0][2], "ConflictingId" if i else "Duplicate"),
            (count, "Duplicate"),
            (post("r", 1, "Press.Count", job="J", left=7), "ConflictingId"),
            (dict(fix, revision=3), "StaleRevision"),
            (fix, "commit"),
            (count, "Duplicate"),
            (fix, "Duplicate"),
            (reverse, "commit"),
            (fix, "Duplicate"),
            (count, "Duplicate"),
            (post("new", 6, "correct", actor="Press", receipt="r", amount=1), "ReversedReceipt"),
            (post("new", 6, "correct", actor="Press", receipt="missing", amount=1), "UnknownReceipt"),
        ]
        for command, expected in sequence:
            replies = []
            for side, plan in enumerate(plans):
                reply, = resume(plan, checkpoints[side], command)
                cp = reply.pop("checkpoint")
                if expected != "commit":
                    assert cp == checkpoints[side]
                checkpoints[side] = cp
                cold, = run(plan, dict(history=history, **command))
                assert cold.pop("history") == history + ([command] if expected == "commit" else [])
                assert cold == reply
                replies.append(reply)
            assert replies[0] == replies[1] and checkpoints[0]["data"] == checkpoints[1]["data"]
            assert replies[0].get("reason", replies[0]["decision"]) == expected
            if expected == "commit":
                history.append(command)
        assert replies[0]["credits"] == [dict(receipt="r", amount=0)]
    print("Both equal-balance histories survive. 24 successive posts agree on replay and restart.")


def replay(plans, trace, history):
    # Try both refusals at the cut just before the correction. Neither
    # may become part of the prefix or change the correction's revision.
    *prior, last = trace["steps"]
    checks = trace["retryChecks"]
    assert [r["reason"] for r in checks] == ["Duplicate", "ConflictingId"]
    assert checks[0]["post"]["id"] == last["event"]["fields"]["receipt"]
    for side, plan in zip(("before", "after"), plans):
        cp = snapshot(plan, "probe", history + prior)["saved"]
        duplicate, conflict, actual = resume(plan, cp, *(r["post"] for r in checks), last)
        assert duplicate["checkpoint"] == conflict["checkpoint"] == cp
        assert [x["reason"] for x in (duplicate, conflict)] == ["Duplicate", "ConflictingId"]
        actual.pop("checkpoint")
        assert actual == trace[side]


def authority(old, changed):
    plans = [pack(old), pack(changed)]
    diff = compare(old, changed, 1, exact=True)
    fresh, = diff["changes"]
    req = fresh["probe"]["request"]
    assert fresh["kind"] == "journal_trace" and len(req["history"]) == 2
    for side, plan in zip(("before", "after"), plans):
        reply, = run(plan, req)
        assert reply == fresh[side + "Reply"]
        for check in fresh["retryChecks"]:
            retry, = run(plan, dict(history=req["history"], **check["post"]))
            assert retry["reason"] == check["reason"] and retry["history"] == req["history"]
    assert len(fresh["retryChecks"]) == 2

    # Start with no receipts. The live search needs the actual job key
    # and a common new ID to obtain a target at the next revision.
    opened = snapshot(plans[0], "opened", [start])
    future = review(old, changed, population([opened]), 1)["witness"]
    assert len(future["steps"]) == 2
    assert future["steps"][0]["event"]["fields"]["job"] == "J"
    replay(plans, future, [start])

    # The first case is settled with no credit. The second has a credit
    # older than 1,024 amendments. The natural next ID is already taken.
    done = post("close", 1, "Press.Complete", job="J", left=12)
    settled = snapshot(plans[0], "settled", [start, done])
    history = [start, dict(count, id="p1026")]
    history.extend(post(f"a.{n}", n, "amend", actor="Desk", amount=15 + n % 2)
                   for n in range(2, 1026))
    active = snapshot(plans[0], "active", history)
    raw = population([settled, active])
    loss = review(old, changed, raw, 1)
    assert "checkpoint" not in json.dumps(loss) and loss["rootCaseId"] == "active"
    trace = loss["witness"]
    step, = trace["steps"]
    assert step["id"] not in {r["id"] for r in history} and step["revision"] == len(history)
    assert step["event"]["fields"]["receipt"] == "p1026"
    assert trace["retryChecks"][0]["post"] == history[1]
    assert trace["before"]["decision"] == "commit" and trace["after"]["reason"] == "Unauthorized"
    replay(plans, trace, history)
    stale = dict(raw, current=dict(raw["current"], rows=[active]))
    refused = review(old, changed, stale, 1)
    assert "witness" not in refused and "roster" in refused["reason"]

    # Re-encoding an old correction under the new authority silently
    # changes its actor unless the original command is checked on reload.
    fixed = snapshot(plans[0], "fixed", [start, count, dict(edit, revision=2)])
    lost = review(old, changed, population([fixed]), 1)
    assert "witness" not in lost and "checkpoint" not in json.dumps(lost)
    assert lost["incompatiblePost"] == dict(id="fix", revision=2, kind="correct",
                                             actor="Press", targetActor="Desk")
    # Rebuild two valid alternatives under the changed authority. Neither
    # can preserve the original retry, even if the credit and revision agree.
    fix = dict(edit, revision=2)
    old_retry, = resume(plans[0], fixed["saved"], fix)
    assert old_retry["reason"] == "Duplicate"
    for uid, expected in [("fix", "ConflictingId"), ("other", "StaleRevision")]:
        substitute = post(uid, 2, "correct", actor="Desk", receipt="r", amount=2)
        candidate = snapshot(plans[1], "fixed", [start, count, substitute])
        retried, = resume(plans[1], candidate["saved"], fix)
        assert retried["reason"] == expected
        assert all(retried[k] == old_retry[k] for k in ("revision", "fields", "credits"))
    denied, = run(plans[1], dict(history=[start, count], **fix))
    assert denied["reason"] == "Unauthorized"
    print("Fresh, newly issued and older receipt witnesses replay. A prior edit blocks reattribution.")


def outputs(old, other, core):
    # Isolate the arithmetic change from the guard and commitment rename.
    other.write_text(core.replace("left = event.left)", "left = event.left + 0)"))
    check, = compare(old, other, 0, exact=True)["checks"]
    assert check["outputCells"] == 1 and check["cells"] == 4
    raw = population([snapshot(pack(old), "probe", [start, count])])
    assert review(old, other, raw)["checks"] == [check]
    assert "rewritten expressions in 1 cell." in call("diff", "--exact", old, other)

    # A literal factor divisible by the divisor gives an exact quotient.
    other.write_text(core.replace("left = event.left)", "left = round_down(event.left * 2 / 2))"))
    assert compare(old, other, 0, exact=True)["checks"] == [check]
    assert review(old, other, raw)["checks"] == [check]
    # The two signed halves add up even for odd amounts.
    other.write_text(core.replace("left = event.left)",
        "left = round_down(event.left / 2) + round_up(event.left / 2))"))
    assert compare(old, other, 0, exact=True)["checks"] == [check]
    assert review(old, other, raw)["checks"] == [check]
    # Reduced fractions cancel across spelling differences, even in a live journal.
    for rhs in ("round_up(event.left / 3) + round_down(event.left * 2 / 3)",
                "round_down(event.left * 4 / 6) + round_up(event.left / 3)",
                "round_half_up(event.left * 2 / 6) + round_half_up(event.left * 4 / 6)",
                "round_half_up(event.left * 2 / 5) + round_half_up(event.left * 3 / 5)"):
        other.write_text(core.replace("left = event.left)", f"left = {rhs})"))
        assert compare(old, other, 0, exact=True)["checks"] == [check]
        assert review(old, other, raw)["checks"] == [check]
    # Normalisation now sees the doubled coefficient under division.
    other.write_text(core.replace("left = event.left)",
        "left = round_down((event.left + event.left) / 2))"))
    assert compare(old, other, 0, exact=True)["checks"] == [check]
    assert review(old, other, raw)["checks"] == [check]
    # The three consecutive floors sum to x for each remainder modulo three.
    # This identity still needs reasoning beyond the supported rewrites.
    other.write_text(core.replace("left = event.left)",
        "left = round_down(event.left / 3) + round_down((event.left + 1) / 3)"
        " + round_down((event.left + 2) / 3))"))
    assert compare(old, other, 3, exact=True)["method"] == "journal comparison"
    miss = compare(old, other)["changes"][-1]
    assert miss["kind"] == "journal_search" and miss["status"] == "inconclusive"
    assert miss["attempts"] <= miss["maxAttempts"]
    unknown = review(old, other, raw, 3)
    assert "witness" not in unknown and "checkpoint" not in json.dumps(unknown)
    other.write_text(core.replace("NoProgress", "Nondecreasing"))
    trace = review(old, other, raw, 1)["witness"]
    step, = trace["steps"]
    assert step["event"]["fields"]["job"] == "J" and not trace["retryChecks"]
    assert trace["before"]["reason"] == "NoProgress" and trace["after"]["reason"] == "Nondecreasing"
    print("A sampled match gives no approval. A changed ordinary rejection is observable.")


def outgoing(folder, core):
    # Both versions save the same balance. Only the outgoing quantity differs.
    paths = []
    for offset in (0, 1):
        src = folder / f"work{offset}.fox"
        request = f"Ledger.Copy(left = event.left + {offset})"
        src.write_text(core.replace("source Desk", "sink Ledger = Copy(left: Copies)\nsource Desk")
                       .replace("left = event.left)\n", f"left = event.left) emit {request}\n")
                       .replace("left = event.left) requests exactly []",
                                f"left = event.left) requests exactly [{request}]"))
        call("check", "--strict", src)
        paths.append(src)
    change, = compare(*paths, 1, exact=True)["changes"]
    assert change["kind"] == "journal_trace" and "changes requests" in change["message"]
    plans = list(map(pack, paths))
    raw = population([snapshot(plans[0], "probe", [start])])
    loss = review(*paths, raw, 1)
    assert "checkpoint" not in json.dumps(loss)
    trace = loss["witness"]
    step, = trace["steps"]
    for n, (side, plan) in enumerate(zip(("before", "after"), plans, strict=True)):
        req = change["probe"]["request"]
        reply, = run(plan, req)
        assert reply == change[side+"Reply"]
        cp = snapshot(plan, "probe", [start])["saved"]
        saved, = resume(plan, cp, step)
        saved.pop("checkpoint")
        assert saved == trace[side]
        for result, post in ((reply, req), (saved, step)):
            left = post["event"]["fields"]["left"]
            assert result["fields"]["left"] == left
            assert result["requests"] == [dict(port="Ledger.Copy", fields=dict(left=left+n))]
    assert trace["before"]["credits"] == trace["after"]["credits"]
    print("Journal output +0 agrees. One extra copy replays from fresh and from a checkpoint.")

    # Retain +1 so even a mistaken double round-down stays in the positive
    # output domain. Both contracts pass before their decisions are compared.
    base = paths[1]
    split = folder / "split.fox"
    for mode in ("up", "half_up", "down"):
        expr = f"round_down(event.left / 2) + round_{mode}(event.left / 2) + 1"
        split.write_text(base.read_text().replace("event.left + 1", expr))
        call("check", "--strict", split)
        if mode != "down":
            compare(base, split, 0, exact=True)
            review(base, split, population([snapshot(plans[1], "original", [start])]))
            continue
        compare(base, split, 1, exact=True)
        cases = [snapshot(plans[1], name, [start]) for name in ("A", "B")]
        held = review(base, split, population(cases), 1)
        step, = held["witness"]["steps"]
        left = step["event"]["fields"]["left"]
        assert left % 2 == 1
        assert [held["witness"][side]["requests"][0]["fields"]["left"]
                for side in ("before", "after")] == [left + 1, left]
    print("Signed halves agree. An odd count exposes the lost copy and holds the roster.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        old, new = (Path(d) / name for name in ("before.fox", "after.fox"))
        core = Path("docs/examples/printing.fox").read_text().split("history Recount")[0]
        old.write_text(core)
        new.write_text(core.replace("Produce", "Fulfil").replace("left = event.left)", "left = event.left + 0)").replace(
            "when event.left < left", "when not (event.left >= left)"))
        agreements(old, new)
        roster(old, new)
        new.write_text(core.replace("correct by Press", "correct by Desk"))
        authority(old, new)
        outputs(old, new, core)
        outgoing(Path(d), core)
