"""Replay synthesised histories independently, including time and reversible discounts."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from checkpoints import run
from journals import pack
from live_layout import mapped
from review import case, population

guide = Path("scientific-guide/uncertainty")
invoices = guide / "invoices"
before, change, candidate = [invoices / (name + ".fox") for name in ("before", "map", "candidate")]


def saved(name):
    return json.loads((invoices / (name + ".json")).read_text())


def packed(tmp, src):
    local = tmp / src.name
    local.write_text(src.read_text())
    return pack(local)


def replay(plan, initial, steps, side):
    # Rebuild each request from the preceding actual reply and the shared
    # input, without taking any saved fields from the diagnostic.
    prior = deepcopy(initial)
    for step in steps:
        request = dict(prior, event=step["event"], ageMs=prior["ageMs"] + step["afterMs"])
        assert request == step[side + "Request"]
        reply, = run(plan, request)
        assert reply == step[side + "Reply"]
        prior = {k: reply[k] for k in ("state", "fields", "ageMs", "stack")}


def billing(tmp):
    old, new = packed(tmp, before), packed(tmp, candidate)
    for name in ("roster", "boundary", "overdue", "undo"):
        data = saved("boundary" if name == "overdue" else name)
        if name == "overdue":
            for k in ("reviewed", "current"):
                data[k]["rows"][0]["saved"]["ageMs"] = 400000
        result = mapped(before, change, candidate, data, 1)
        steps = result["witness"]["steps"]
        active = data["current"]["rows"][-1]
        assert result["rootCaseId"] == active["caseId"]
        search = result["search"]
        assert search["method"] == "symbolic paths" and not search["solverFailed"]
        assert search["depthTried"] == len(steps) <= search["maxSteps"] == 8
        assert 0 < search["queries"] <= search["maxQueries"] == 512
        assert 0 < result["attempts"] <= 512
        if name == "roster":
            assert steps[0]["event"] == dict(port="Firm.Quote", fields=dict(units=9000))
        if name == "undo":
            assert steps[0]["event"] == "undo"
        else:
            assert steps[-3]["event"] == "wake"
            assert steps[-3]["afterMs"] == {"roster": 300001, "boundary": 1, "overdue": 0}[name]
        assert steps[-2]["event"] == dict(port="Firm.Discount", fields=dict(units=1223))
        assert steps[-1]["event"]["port"] == "Firm.Invoice"
        for side, value in (("before", 7777), ("after", 9000)):
            work = steps[-1][side + "Reply"]["requests"]
            assert work == [dict(port="Accounts.Collect", fields=dict(units=value))]
        start = active["saved"]
        replay(old, start, steps, "before")
        moved = deepcopy(start)
        if moved["state"] == "Ready":
            fields = moved["fields"]
            fields["unused"] = 10000 - fields.pop("net")
        replay(new, moved, steps, "after")
    print("Both payloads, the elapsed time and the full undo path replay against packed policies.")


def gate():
    # Only two distinct search roots. Every reviewed ID still matters.
    rows = [case(str(i), "Sent") for i in range(513)] + [case("last", "fresh")]
    data = population(rows)
    held = mapped(before, change, candidate, data, 1)
    assert held["rootCaseId"] == "last" and held["search"]["roots"] == 2
    stale = deepcopy(data)
    stale["current"] = deepcopy(data["current"])
    stale["current"]["rows"][400]["saved"]["ageMs"] += 1
    stopped = mapped(before, change, candidate, stale, 1)
    assert "stale" in stopped["reason"] and "search" not in stopped and "witness" not in stopped

    # The exception is reachable from fresh but impossible once the
    # quote is fixed at 6723. A discount cannot raise it to 7777.
    constrained = population([case("short", "Agreed", quoted=6723)])
    pending = mapped(before, change, candidate, constrained, 3)
    assert not pending["search"]["solverFailed"] and "witness" not in pending
    supplied = population([case("import", "Ready", quoted=9000, net=7777)])
    now = mapped(before, change, candidate, supplied, 1)
    step, = now["witness"]["steps"]
    assert step["event"]["port"] == "Firm.Invoice"
    print("A stale duplicate blocks the roster. A locally possible disagreement can be unreachable.")


def scaled(src):
    code, contracts = src.split("contracts complete")
    if "state Waiting(" in code:
        code = code.replace("amount) -> Waiting(round, left = amount)",
                            "amount) {\n    when amount <= 1000 -> Waiting(round, left = amount)\n"
                            "    else -> reject Excess\n  }")
        contracts = contracts.replace("on Office.File must commit",
                                      "on Office.File when event.amount <= 1000 must commit")
    else:
        code = code.replace("    when round == 1",
                            "    require amount <= 1000 else -> reject Excess\n    when round == 1")
        contracts = contracts.replace("Office.File when event.round",
                                      "Office.File when event.amount <= 1000 and event.round")
    return (code.replace("left = amount)", "left = amount * 10)") + "contracts complete" +
            contracts.replace("left = event.amount)", "left = event.amount * 10)") +
            "\ncontract TooMuch { in fresh on Office.File when event.amount > 1000 must reject Excess }\n")


def depth(tmp):
    d = guide / "instalments"
    data = json.loads((d / "filing.json").read_text())
    a, b = tmp / "left.fox", tmp / "right.fox"
    a.write_text(scaled((d / "filing-1.fox").read_text()))
    manual = scaled((d / "manual.fox").read_text())
    for target, payments in ((7777, 3), (7774, 6), (7773, 7)):
        b.write_text(manual.replace("7777", str(target)))
        result = mapped(a, d / "split.fox", b, data, 1)
        search = result["search"]
        if payments == 7:
            assert 0 < search["loopQueries"] <= search["queries"] <= 512
            assert search["expandedSteps"] == 9 and search["repeatedSteps"] == payments
        else:
            assert "loopQueries" not in search
        steps = result["witness"]["steps"]
        assert steps[0]["event"]["fields"]["amount"] == 778
        assert [x["event"]["port"] for x in steps[1:]] == ["Office.Pay"] * payments + ["Office.Accept"]
        assert steps[-1]["afterReply"]["reason"] == "Manual"
    # Prove the depth control really does have a distinguishing ninth call.
    decisions = []
    for plan in (pack(a), pack(b)):
        initial = data["current"]["rows"][1]["saved"]
        observed, = run(plan, dict(initial, event=dict(port="Office.File", fields=dict(amount=778, round=1))))
        for event in ["Office.Pay"] * 7 + ["Office.Accept"]:
            prior = {k: observed[k] for k in ("state", "fields", "ageMs", "stack")}
            observed, = run(plan, dict(prior, event=event))
        decisions.append(observed["decision"])
    assert decisions == ["commit", "reject"]
    print("Scaled input 778 found at depths five and eight. Counted replay found the ninth call.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        billing(Path(work))
        gate()
        depth(Path(work))
