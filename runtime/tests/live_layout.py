"""State and field renames at an actual live cut, including undo and expiry."""
from itertools import combinations
import json
from pathlib import Path
import tempfile

from checkpoints import call, run
from journals import pack
from review import case, population

examples = Path("docs/examples")


def mapped(before, mapping, after, data, code=0):
    out = json.loads(call("migrate", "--json", "--review", "-", "--map", mapping,
                          before, after, rows=[data], code=code))
    assert out["status"] == {0: "eligible", 1: "retained", 3: "inconclusive"}[code], out
    assert out["installed"] is out["certified"] is False
    assert ("replacement" in out) == (code == 0)
    return out


def jobs():
    folder = examples / "upgrade"
    paths = [folder / f"{n}.fox" for n in ("before", "map", "after")]
    x = case("A", "Waiting", 300000, job="key-A")
    y = case("B", "Waiting", 90000, job="key-B")
    data = population([x, y])
    raw = dict(data, current=dict(edition=1, rows=[y, x]))
    out = mapped(*paths, raw)
    assert out["replacement"] == dict(edition=2, rows=[
        case("B", "Submitted", 90000, job="key-B"), case("A", "Submitted", 300000, job="key-A")])
    assert out["checks"][0]["method"] == "state rename"
    for wrong in ([x], [y, y], [x, dict(y, revision=6)],
                  [y, case("A", "Waiting", 300001, job="key-A")]):
        mapped(*paths, dict(data, current=dict(edition=1, rows=wrong)), 1)
    mapped(*paths, dict(data, targetEdition=1), 1)


def field(folder):
    old, mapping, new = (folder / f"{name}.fox" for name in ("source", "rename", "target"))
    # Spell the test explicitly because the external field keeps its old name.
    source = (examples / "deadline.fox").read_text().replace(
        "matching attempt else", "require event.attempt == state.attempt else")
    target = (source.replace("Waiting", "Submitted").replace("StopSubmitted", "StopWaiting")
              .replace("Submitted(attempt:", "Submitted(number:")
              .replace("Submitted(attempt =", "Submitted(number =")
              .replace("Submitted(attempt)", "Submitted(number as attempt)")
              .replace("state.attempt", "state.number"))
    old.write_text(source)
    new.write_text(target)
    mapping.write_text("migrate Support.Deadline process Reply { "
                       "state Waiting(attempt) -> Submitted(number = attempt) }")
    initial = case("T", "Waiting", 300000, attempt=1)
    batch = population([initial, case("U", "Answered")])
    out = mapped(old, mapping, new, batch)
    assert out["checks"][0]["method"] == "symbolic layout"
    replacement, unchanged = out["replacement"]["rows"]
    assert replacement == case("T", "Submitted", 300000, number=1)
    assert unchanged == case("U", "Answered")
    before, after = pack(old), pack(new)
    for age in (299999, 300000, 300001):
        replies = [run(plan, dict(row["saved"], event="Desk.Retry", ageMs=age))[0]
                   for plan, row in ((before, initial), (after, replacement))]
        assert replies[0]["requests"] == replies[1]["requests"]
        assert [r["port"] for r in replies[1]["requests"]] == [
            "AI.Cancel", "AI.Draft" if age <= 300000 else "People.Assign"]
        if age <= 300000:
            assert replies[1]["fields"] == {"number": 2}
    new.write_text(target.replace("5min", "6min").replace("300001ms", "360001ms"))
    mapped(old, mapping, new, batch, 1)


def undo(folder):
    old = examples / "budget.fox"
    mapping = folder / "rename.fox"
    mapping.write_text("migrate Project.Allocation process Budget { state Draft -> Plan }")
    new = folder / "plan.fox"
    new.write_text(old.read_text().replace("Draft", "Plan").replace("RestorePlan", "RestoreDraft"))
    saved = case("P", "Draft", 23, limit=20, used=9)
    saved["saved"]["stack"] = [dict(state="Draft", fields=dict(limit=20, used=k)) for k in (4, 1)]
    moved, = mapped(old, mapping, new, population([saved]))["replacement"]["rows"]
    frame = moved["saved"]
    assert frame["state"] == "Plan" and frame["ageMs"] == 23
    assert frame["stack"] == [dict(state="Plan", fields=dict(limit=20, used=k)) for k in (4, 1)]
    reply, = run(pack(new), dict(frame, event="undo"))
    assert reply["state"] == "Plan" and reply["fields"]["used"] == 4


def conversion(folder):
    guide = Path("scientific-guide/uncertainty")
    d = guide / "permits"
    old, mapping, new = (d / f"{n}.fox" for n in ("before", "split", "after"))
    raw = json.loads((d / "roster.json").read_text())
    moved = mapped(old, mapping, new, raw)
    rows = moved["replacement"]["rows"]
    assert rows == [case("A", "Initial", 300000), case("B", "Appeal", 300001)]
    assert moved["checks"][0]["records"] == 4
    # The reverse map reconstructs every stored field, without a new opening.
    reverse = folder / "reverse.fox"
    reverse.write_text("""migrate Council.Permits process Review at 2 -> 3 {
      state Initial -> Waiting(round = 1)
      state Appeal -> Waiting(round = 2)
    }""")
    back = mapped(new, reverse, old, dict(raw, current=moved["replacement"],
                  reviewed=moved["replacement"], targetEdition=3))
    assert back["replacement"]["rows"] == raw["current"]["rows"]
    # A missing destination or collision matters even if only A is live.
    source = mapping.read_text()
    edited = folder / "edited.fox"
    for bad, reason in [
            (source.replace("== 2", "== 1"), "exactly one"),
            (source.replace("== 2", "== 3"), "exactly one"),
            (source.replace("-> Appeal", "-> Initial"), "merges"),
            (source.replace("1 -> 2", "2 -> 3"), "editions")]:
        edited.write_text(bad)
        held = mapped(old, edited, new, population([raw["current"]["rows"][0]]), 1)
        assert reason in held["reason"], held
    # An invertible split can still switch the authority for an overdue file.
    edited.write_text(source.replace("== 1", "== 3").replace("== 2", "== 1").replace("== 3", "== 2"))
    held = mapped(old, edited, new, raw, 1)
    step, = held["witness"]["steps"]
    assert step["beforeReply"]["requests"] != step["afterReply"]["requests"]
    assert step["beforeRequest"]["ageMs"] == 300001
    later = folder / "later.fox"
    later.write_text(new.read_text().replace("5min", "6min"))
    assert mapped(old, mapping, later, raw, 1)["witness"]["difference"] == "deadline"
    print("Round number recovered from either stage. A reversed split changes the overdue work.")

    d = guide / "allocation"
    old, mapping, new = (d / f"{n}.fox" for n in ("before", "map", "after"))
    prior = case("A", "Draft", 71, used=3)
    prior["saved"]["stack"] = [dict(state="Draft", fields=dict(used=k)) for k in (1, 0)]
    batch = population([prior, case("B", "Draft", used=0)])
    converted = mapped(old, mapping, new, batch)
    frame = converted["replacement"]["rows"][0]["saved"]
    assert frame["fields"] == {"available": 1} and frame["ageMs"] == 71
    assert [r["fields"]["available"] for r in frame["stack"]] == [3, 4]
    bundle = folder / "allocation.turn"
    bundle.write_text(call("pack", new))
    undone, = run(bundle, dict(frame, event="undo"))
    assert undone["fields"] == {"available": 3}
    again, = run(bundle, dict(state=undone["state"], fields=undone["fields"],
                              stack=undone["stack"], event="undo", ageMs=0))
    assert again["fields"] == {"available": 4} and again["stack"] == []

    # Only the last undo entry has used=0. Even a second clause producing
    # the identical target must keep both cases in the current edition.
    other = case("B", "Draft", used=2)
    clause = "state Draft(used) -> Draft(available = 4 - used)"
    zero = clause.replace(" ->", " when used == 0 ->")
    positive = clause.replace(" ->", " when used > 0 ->")
    for clauses in (positive, clause + "\n  " + zero):
        edited.write_text(mapping.read_text().replace(clause, clauses))
        for order in ([other, prior], [prior, other]):
            reason = mapped(old, edited, new, population(order), 1)["reason"]
            assert "exactly one" in reason and '"used":0' in reason, reason

    for value in (5, "0"):
        last = dict(state="Draft", fields=dict(used=value))
        broken = dict(prior, saved=dict(prior["saved"], stack=[prior["saved"]["stack"][0], last]))
        reason = mapped(old, mapping, new, population([other, broken]), 1)["reason"]
        assert "Case A" in reason and "stack[1].fields.used" in reason, reason

    edited.write_text(mapping.read_text().replace("4 - used", "used"))
    assert mapped(old, edited, new, batch, 1)["witness"]["steps"]
    edited.write_text(mapping.read_text().replace("4 - used", "5 - used"))
    mapped(old, edited, new, batch, 1)
    print("Converting used to available preserves the entire undo stack and all future work.")


def shared_histories():
    # A proof can be shared across identical roots. Reissue still owes
    # each case its own revision and the full stack in the supplied order.
    folder = Path("scientific-guide/uncertainty/allocation")
    paths = [folder / f"{n}.fox" for n in ("before", "map", "after")]
    histories = [seq[::-1] for n in range(1, 6) for seq in combinations(range(5), n)]

    def record(i, field, value):
        current, *undo = histories[i % len(histories)]
        entry = case(f"P{i:04}", "Draft", i % 3, **{field: value(current)})
        entry["revision"] = i % 11
        entry["saved"]["stack"] = [dict(state="Draft", fields={field: value(k)}) for k in undo]
        return entry

    ids = range(1000)
    rows = [record(i, "used", lambda k: k) for i in ids]
    batch = population(rows)
    batch["current"] = dict(edition=1, rows=rows[::-1])
    out = mapped(*paths, batch)
    expected = [record(i, "available", lambda k: 4 - k) for i in reversed(ids)]
    assert out["replacement"] == dict(edition=2, rows=expected)
    assert len(out["checks"]) == 3 * len(histories)

    # Break the final row in both snapshots to rule out a stale review.
    saved = record(len(histories) - 1, "used", lambda k: k)["saved"]
    saved["stack"][-1]["fields"]["used"] = 5
    rows[0]["saved"] = saved
    reason = mapped(*paths, batch, 1)["reason"]
    assert "Case P0000" in reason and "stack[3].fields.used" in reason, reason


def guarded(folder):
    guide = Path("scientific-guide/uncertainty/instalments")
    old, mapping, new = (guide / f"{n}.fox" for n in ("before", "split", "after"))
    raw = json.loads((guide / "roster.json").read_text())
    out = mapped(old, mapping, new, raw)
    assert out["replacement"]["rows"] == [case("A", "Initial", 300000, left=3),
                                           case("B", "Appeal", 300001, left=2)]
    assert all(r["method"] == "symbolic partition" for r in out["checks"])
    assert all(r["recovery"] == "guarded" for r in out["checks"])
    first, second = raw["current"]["rows"]
    stale = dict(raw, current=dict(edition=1, rows=[first, dict(second, revision=6)]))
    assert "stale" in mapped(old, mapping, new, stale, 1)["reason"]
    one = population([first])
    source = mapping.read_text()
    edited = folder / "guarded.fox"
    # All four faults are outside case A. A valid live row cannot excuse them.
    for text, reason in [
            (source.replace("== 2", "== 3"), "exactly one"),
            (source.replace("== 1", ">= 1"), "exactly one"),
            (source.replace("Appeal(left)", "Initial(left)"), "merges"),
            (source.replace("Appeal(left)", "Appeal(left = left + 1)"), "Invalid target")]:
        edited.write_text(text)
        held = mapped(old, edited, new, one, 1)
        assert reason in held["reason"] and '"round":2' in held["reason"], held
    # Invertibility alone does not determine who receives the escalation.
    edited.write_text(source.replace("== 1", "== 3").replace("== 2", "== 1").replace("== 3", "== 2"))
    wrong = mapped(old, edited, new, raw, 1)
    step, = wrong["witness"]["steps"]
    assert step["beforeReply"]["requests"] != step["afterReply"]["requests"]
    # A conditional fault changes only the second live case. No partial movement.
    bad = folder / "authority.fox"
    bad.write_text(new.read_text().replace("Escalate(round = 2)", "Escalate(round = 1)"))
    mapped(old, mapping, bad, one)
    assert mapped(old, mapping, bad, raw, 1)["rootCaseId"] == "B"
    # Contest changes the old round in place. The corresponding change
    # of state in the target restarts the deadline despite identical work.
    def contest(text, tags):
        text = text.replace("| Settle", "| Settle | Contest")
        for tag in tags:
            target = "Waiting(round = 2, left" if tag == "Waiting" else "Appeal(left"
            pattern = "(round, left)" if tag == "Waiting" else "(left)"
            decl = f"  in {tag}{pattern} {{"
            text = text.replace(decl, decl + f"\n    on Office.Contest -> {target})")
            text += (f"contract Contest{tag} {{\n  in {tag} on Office.Contest "
                     f"must commit {target} = state.left) requests exactly []\n}}\n")
        return text
    left, right = folder / "first.fox", folder / "second.fox"
    left.write_text(contest(old.read_text(), ["Waiting"]))
    right.write_text(contest(new.read_text(), ["Initial", "Appeal"]))
    step, = mapped(left, mapping, right, raw, 1)["witness"]["steps"]
    assert step["event"]["port"] == "Office.Contest"
    assert (step["beforeReply"]["wakeInMs"], step["afterReply"]["wakeInMs"]) == (1, 300001)
    # A stable partition works even when explicit closure is too large.
    big = population([first, case("L", "Waiting", left=10000, round=2)])
    out = mapped(old, mapping, new, big)
    assert out["checks"][1]["method"] == "symbolic partition"
    assert out["replacement"]["rows"][1] == case("L", "Appeal", left=10000)
    # Also widen the public inlet. The remaining proof cannot enumerate
    # either its 20,002 typed submissions or the 10,001 possible balances.
    left, right = guide / "filing-1.fox", guide / "filing-2.fox"
    assert mapped(left, mapping, right, big)["replacement"] == out["replacement"]
    # From fresh, either round is possible. Cross the filing step and
    # prove a closed region at both successors, without a 10,000-step walk.
    open_case = population([first, case("L", "fresh")])
    pending = mapped(old, mapping, new, open_case)
    assert pending["checks"][1]["symbolicRoots"] == 2
    assert pending["checks"][1]["states"] == 3
    assert pending["replacement"]["rows"][1] == case("L", "fresh")
    # Proving the first branch says nothing about a faulty second one.
    held = mapped(old, mapping, bad, open_case, 1)
    assert held["rootCaseId"] == "L"
    path = held["witness"]["steps"]
    assert path[0]["event"]["fields"]["round"] == 2
    assert path[-1]["beforeReply"]["requests"] != path[-1]["afterReply"]["requests"]
    # The wider port precludes explicit prefix exploration. It now has
    # a proof through the inverse on both destination stages.
    expanded = mapped(left, mapping, right, open_case)
    assert expanded["replacement"] == pending["replacement"]
    assert all(c["method"] == "symbolic branches" for c in expanded["checks"])
    print("Both instalment branches recover their records, including after a new filing.")


def wide(folder):
    guide = Path("scientific-guide/uncertainty/allocation")
    old, mapping, new = (folder / f"{n}.fox" for n in ("before", "map", "after"))
    for dst in (old, mapping, new):
        dst.write_text((guide / dst.name).read_text().replace("4", "10000"))
    prior = case("A", "Draft", 71, used=9999)
    prior["saved"]["stack"] = [dict(state="Draft", fields=dict(used=k)) for k in (7000, 0)]
    batch = population([prior, case("B", "Draft", used=0)])
    out = mapped(old, mapping, new, batch)
    assert out["checks"][0] == dict(method="symbolic layout", templates=3, routes=9)
    after = out["replacement"]["rows"][0]["saved"]
    assert after["ageMs"] == 71 and after["fields"] == {"available": 1}
    assert [r["fields"]["available"] for r in after["stack"]] == [3000, 10000]
    a, b = pack(old), pack(new)
    for event in ["undo", "Owner.Publish", *[dict(port="Owner.Reserve", fields=dict(units=k))
                                               for k in (0, 1, 2, 10000)]]:
        left, = run(a, dict(prior["saved"], event=event))
        right, = run(b, dict(after, event=event))
        for key in ("decision", "reason", "state", "requests", "ageMs", "wakeInMs"):
            assert left.get(key) == right.get(key)
        if left["state"] == "Draft":
            assert left["fields"]["used"] + right["fields"]["available"] == 10000
    stale = dict(batch, current=dict(edition=1, rows=[prior, case("B", "Draft", used=1)]))
    assert "stale" in mapped(old, mapping, new, stale, 1)["reason"]

    # Every current value converts but the map fails elsewhere in the declared domain.
    rule = mapping.read_text()
    for change, why in [("0", "merges"), ("10001 - used", "Invalid target")]:
        mapping.write_text(rule.replace("10000 - used", change))
        assert why in mapped(old, mapping, new, population([prior]), 1)["reason"]
    # At zero the two outputs agree only because of the guard.
    line = rule.splitlines()[1]
    zero = line.replace("->", "when used == 0 ->").replace("10000 - used", "10000")
    rest = line.replace("->", "when used > 0 ->")
    split = rule.replace(line, zero + "\n" + rest)
    mapping.write_text(split)
    common = mapped(old, mapping, new, batch)
    assert common["guardedTemplate"] and common["replacement"] == out["replacement"]
    # Timing, an independent source and a guarded proof share one proposal.
    reference = folder / "independent.json"
    reference.write_text(json.dumps({key: batch[key] for key in ("roster", "current")}))
    timed = dict(batch, callGapMs=dict(min=1, max=3))
    args = ("migrate", "--json", "--review", "-", "--against", reference, "--map",
            mapping, old, new)
    approved = json.loads(call(*args, rows=[timed]))
    assert approved == dict(common, sourceCompared=True, callGapMs=timed["callGapMs"])
    # The current row still looks identical until the second undo.
    altered = json.loads(json.dumps(timed))
    altered["current"]["rows"][0]["saved"]["stack"][1]["fields"]["used"] = 1
    rejected = json.loads(call(*args, rows=[altered], code=1))
    assert rejected["status"] == "retained" and "replacement" not in rejected
    assert "stale" in mapped(old, mapping, new, altered, 1)["reason"]
    mapping.write_text(split.replace("used > 0", "used >= 0"))
    assert "exactly one" in mapped(old, mapping, new, batch, 1)["reason"]
    mapping.write_text(rule)
    good = new.read_text()
    # Same integer limit, expressed in the opposite direction or with a strict cut.
    for equivalent in ("available >= event.units", "event.units < available + 1",
                       "available + 1 > event.units"):
        new.write_text(good.replace("event.units <= available", equivalent))
        assert mapped(old, mapping, new, batch)["replacement"] == out["replacement"]
    # The inverse still works. Reject only after replaying actual public work.
    new.write_text(good.replace("10000 - available", "available")
                   .replace("10000 - state.available", "state.available"))
    bad = mapped(old, mapping, new, batch, 1)
    step, = bad["witness"]["steps"]
    assert step["beforeReply"]["requests"][0]["fields"] == {"units": 9999}
    assert step["afterReply"]["requests"][0]["fields"] == {"units": 1}
    # Changed guard. Check the union of live stages for closure.
    new.write_text(good.replace("units <=", "units <"))
    # The only immediate difference is 3,751 units, a value absent from both sources.
    opened = population([case("D", "Draft", used=6249), case("C", "Published")])
    changed = mapped(old, mapping, new, opened, 1)
    step, = changed["witness"]["steps"]
    assert step["beforeRequest"]["event"] == dict(port="Owner.Reserve", fields=dict(units=3751))
    assert step["beforeReply"]["decision"] == "commit"
    assert step["afterReply"]["reason"] == "OverLimit"
    done = mapped(old, mapping, new, population([case("C", "Published")]))
    assert done["checks"][0] == dict(method="symbolic live stages", stages=["Published"], templates=3)
    # A full draft is in the affected stage, but no immediate reservation changes.
    pending = mapped(old, mapping, new, population([case("E", "Draft", used=10000)]), 3)
    assert "unresolved" in pending["reason"]
    # Synthetic stack. The checker must honour every supplied undo record.
    saved = case("C", "Published")
    saved["saved"]["stack"] = [dict(state="Draft", fields=dict(used=6249))]
    restored = mapped(old, mapping, new, population([saved]), 1)
    undo, reservation = restored["witness"]["steps"]
    assert undo["event"] == "undo"
    assert reservation["event"]["fields"] == {"units": 3751}
    assert reservation["beforeReply"]["decision"] == "commit"
    assert reservation["afterReply"]["reason"] == "OverLimit"
    # The expiry itself reaches Draft, even without an explicit reopening event.
    def reopen(body, init):
        trigger = f"  in Published {{ after 5min -> Draft({init}) }}"
        promise = f"contract Reopen {{ in Published after 5min must commit Draft({init}) requests exactly [] }}"
        return body.replace("  otherwise reject Closed", trigger + "\n  otherwise reject Closed").replace(
            "contract OpenBudget", promise + "\ncontract OpenBudget")

    first, second = folder / "first.fox", folder / "second.fox"
    first.write_text(reopen(old.read_text(), "used = 0"))
    second.write_text(reopen(new.read_text(), "available = 10000"))
    due = mapped(first, mapping, second, population([case("Annual", "Published", 300000)]), 1)
    step, = due["witness"]["steps"]
    assert step["afterMs"] == 1
    assert [a["decision"] for a in step["beforeReply"]["answers"]] == ["commit", "commit"]
    assert [a["decision"] for a in step["afterReply"]["answers"]] == ["commit", "reject"]

    # Each reservation is now one lot of 5,001. The public alphabet is tiny even though
    # the private domain is still wide. Only old published cases are safe.
    def one_lot(body):
        single = "".join(line for line in body.splitlines(keepends=True)
                         if "EmptyReservation" not in line)
        single = single.replace("Reserve(units: Units)", "Reserve").replace("event.units > 0 and ", "")
        return single.replace("event.units", "5001")

    old.write_text(one_lot(old.read_text()))
    new.write_text(one_lot(good.replace("10000 - available", "available")
                           .replace("10000 - state.available", "state.available")))
    fixed = mapped(old, mapping, new, population([case("C", "Published")]))
    assert fixed["checks"][0]["method"] == "symbolic live stages"
    assert mapped(old, mapping, new, population([case("D", "Draft", used=5001)]), 1)["witness"]["steps"]
    # Within Draft, distinguish the exact remaining rights of individual records.
    new.write_text(one_lot(good.replace("units <=", "units <")))
    fixed = mapped(old, mapping, new, population([case("D", "Draft", used=5001)]))
    assert fixed["checks"][0]["recovery"] == "symbolic"
    assert fixed["checks"][0]["method"] == "layout closure"
    assert mapped(old, mapping, new, population([case("D", "Draft", used=4999)]), 1)["witness"]["steps"]
    print("10,003 records, two live cases, an undo stack, and a one-call counterexample.")


if __name__ == "__main__":
    jobs()
    shared_histories()
    with tempfile.TemporaryDirectory() as d:
        field(Path(d))
        undo(Path(d))
        conversion(Path(d))
        guarded(Path(d))
        wide(Path(d))
    rates = examples / "rates"
    result = mapped(rates / "before.fox", rates / "upgrade.fox", rates / "after.fox",
                    population([case("Z", "Priced", lane="Priority", price="100.00")]))
    assert result["checks"][0]["method"] == "symbolic layout"
    assert result["replacement"]["rows"] == [case("Z", "Quoted", service="Priority", price="100.00")]
    print("Renames preserve jobs, signed-off snapshots, deadline work, undo and decimal prices.")
