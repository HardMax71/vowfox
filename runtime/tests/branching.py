"""Filing choices too large for the explicit migration graph."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from checkpoints import run
from journals import pack
from live_layout import mapped
from review import case, population

source = Path("scientific-guide/uncertainty/instalments")
old, change, new = (source / f"{n}.fox" for n in ("filing-1", "split", "filing-2"))
roster = json.loads((source / "filing.json").read_text())


def approved(a, b, raw):
    report = mapped(a, change, b, raw)
    assert report["roster"] == raw["roster"]
    for proof in report["checks"]:
        assert proof["method"] == "symbolic branches" and proof["recovery"] == "guarded"
        assert set(proof["stages"]) == {"fresh", "Initial", "Appeal", "Done"}
    return report["replacement"]


def sizes(tmp):
    result = approved(old, new, roster)
    assert result["rows"] == [case("A", "Initial", 300000, left=3), case("B", "fresh")]
    cycle = mapped(source / "cycle-1.fox", source / "cycle-map.fox", source / "cycle-2.fox", roster)
    assert cycle["replacement"] == result
    for proof in cycle["checks"]:
        assert proof["method"] == "symbolic branches" and "Round3" in proof["stages"]
    for fault in ("revision", "roster", "age"):
        bad = deepcopy(roster)
        if fault == "revision":
            bad["current"]["rows"][1]["revision"] += 1
        elif fault == "roster":
            bad["roster"].pop()
        else:
            bad["current"]["rows"][1]["saved"]["ageMs"] += 1
        mapped(old, change, new, bad, 1)
    # Increase the number of filings to 2^32, without increasing the
    # number of guard cells. Also try a small private record domain.
    a, b = tmp / "a.fox", tmp / "b.fox"
    for src, dst in ((old, a), (new, b)):
        dst.write_text(src.read_text().replace("..10000]", "..2147483647]"))
    assert approved(a, b, roster) == result
    for src, dst in ((old, a), (new, b)):
        dst.write_text(src.read_text().replace("type Units = Int[0..10000]",
                                               "type Units = Int[0..3]\ntype Code = Int[0..10000]")
                       .replace("amount: Units)", "amount: Units, code: Code)")
                       .replace("File(round, amount)", "File(round, amount, code)"))
    assert approved(a, b, roster) == result
    print("Both filings covered through the largest Int bound. Stale or missing cases block replacement.")


def incorrect(tmp):
    a, b = tmp / "a.fox", tmp / "b.fox"
    a.write_text(old.read_text())
    b.write_text(new.read_text().replace("Escalate(round = 2)", "Escalate(round = 1)"))
    out = mapped(a, change, b, roster, 1)
    assert out["rootCaseId"] == "B"
    filing, wake = out["witness"]["steps"]
    assert filing["event"]["fields"]["round"] == 2 and wake["event"] == "wake"
    assert filing["beforeReply"]["wakeInMs"] == wake["afterMs"] == 300001
    assert wake["beforeReply"]["requests"] != wake["afterReply"]["requests"]
    for prefix, plan in (("before", pack(a)), ("after", pack(b))):
        assert run(plan, *(step[prefix+"Request"] for step in (filing, wake))) == [
            step[prefix+"Reply"] for step in (filing, wake)]
    # A change to a later acceptance is real, but the quick witness search
    # tries only initial events and the following wake. Silence proves nothing.
    b.write_text(new.read_text().replace("on Office.Accept -> Done",
                 "on Office.Accept { when left == 7777 -> reject Manual else -> Done }")
                 .replace("on Office.Accept must commit Done requests exactly []",
                          "on Office.Accept when state.left != 7777 must commit Done requests exactly []\n"
                          "}\ncontract ManualFile {\n"
                          "  in Initial | Appeal on Office.Accept when state.left == 7777 must reject Manual"))
    held = mapped(a, change, b, roster, 3)
    assert "witness" not in held and held["attempts"] <= 512
    # The two commands below give an independent counterexample outside
    # the search. Keeping the roster on its current edition is essential.
    outcomes = []
    for plan in (pack(a), pack(b)):
        start = dict(state="fresh", ageMs=0, fields={}, stack=[],
                     event=dict(port="Office.File", fields=dict(round=2, amount=7777)))
        filed, = run(plan, start)
        accept = {key: filed[key] for key in ("state", "fields", "ageMs", "stack")}
        answer, = run(plan, dict(accept, event="Office.Accept"))
        outcomes.append(answer["decision"])
    assert outcomes == ["commit", "reject"]
    print("A filing followed by expiry exposes a wrong escalation. A later acceptance stays unresolved.")


def duplicate(tmp):
    # Extra and Appeal have the same inverse. All reverse route checks
    # agree, but a small filing enters Extra instead of the promised Appeal.
    mapping = tmp / "duplicate.fox"
    mapping.write_text(change.read_text().replace("}",
        "  state Waiting(round, left) when round == 2 and left < 0 -> Extra(left)\n}"))
    text = new.read_text()
    arm = text[text.index("  in Appeal(left)"):text.index("  otherwise reject")]
    pay = text[text.index("contract PayAppeal {"):text.index("contract SettleInitial {")]
    settle = text[text.index("contract SettleAppeal {"):]
    b = tmp / "target.fox"
    b.write_text(text.replace("| Appeal(left: Units) | Done", "| Appeal(left: Units) | Extra(left: Units) | Done")
                 .replace(arm, arm + arm.replace("Appeal", "Extra"))
                 .replace("    else -> Appeal", "    when amount <= 1 and round == 2 -> Extra(left = amount)\n"
                          "    else -> Appeal")
                 .replace("event.round == 2 must commit Appeal",
                          "event.round == 2 and event.amount <= 1 must commit Extra(left = event.amount) "
                          "requests exactly []\n}\ncontract Larger {\n"
                          "  in fresh on Office.File when event.round == 2 and event.amount > 1 must commit Appeal")
                 .replace("Initial | Appeal on Office.Accept", "Initial | Appeal | Extra on Office.Accept")
                 .replace("in Appeal after", "in Appeal | Extra after")
                 + (pay + settle).replace("Appeal", "Extra"))
    held = mapped(old, mapping, b, roster, 1)
    step, = held["witness"]["steps"]
    assert step["beforeReply"]["fields"]["round"] == 2
    assert step["afterReply"]["state"] == "Extra"
    print("Two stages recover the same record. Only the declared forward choice is allowed.")


def stacks(tmp):
    a, b = tmp / "a.fox", tmp / "b.fox"
    for src, dst, tags in ((old, a, ["Waiting"]), (new, b, ["Initial", "Appeal"])):
        rules = "".join(f"  reversible in {tag} on Office.Pay\n" for tag in tags)
        dst.write_text(src.read_text() + "\nundo {\n" + rules + "}\n")
    first = case("A", "Waiting", 300000, round=1, left=3)
    first["saved"]["stack"] = [dict(state="Waiting", fields=dict(round=1, left=x)) for x in (4, 5)]
    data = population([first, case("B", "fresh")])
    result = approved(a, b, data)
    assert result["rows"][0]["saved"]["stack"] == [
        dict(state="Initial", fields=dict(left=x)) for x in (4, 5)]
    # The current row still maps. The first undo now resets just one clock.
    first["saved"]["stack"][0]["fields"]["round"] = 2
    held = mapped(a, change, b, data, 1)
    undo, = held["witness"]["steps"]
    assert undo["event"] == "undo"
    assert (undo["beforeReply"]["wakeInMs"], undo["afterReply"]["wakeInMs"]) == (1, 300001)
    print("Undo adjacency is checked on the actual stack. A hidden reset holds the entire roster.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        sizes(Path(work))
        incorrect(Path(work))
        duplicate(Path(work))
        stacks(Path(work))
