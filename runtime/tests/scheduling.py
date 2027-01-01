"""Run the same mapped reviews on a crowded roster and on competing routes.

Pass --full for the research matrix. Use --baseline with the executable at
407b831 to replay the same separating inputs even when its search missed.
"""
import json
from pathlib import Path
import sys
import tempfile

from acceleration import before, change, changed_expiry, manual, verify_both, write
from checkpoints import call, run
from journals import pack
from live_layout import mapped
from preimages import scaled
from review import case, population

baseline = "--baseline" in sys.argv
full = "--full" in sys.argv


def source(src, ports, last, reversible, double, hole=False):
    tags = ["Waiting"] if "state Waiting(" in src else ["Initial", "Appeal"]
    if not hole:
        src = scaled(src)
    names = [f"Extra{i}" for i in range(1, ports + 1)]
    events = names + ["Pay", "Settle"]
    events.insert(len(events) if last else 0, "Accept")
    src = src.replace("Accept | Pay | Settle", " | ".join(events))
    for tag in tags:
        prev, old = ("round, ", "round = state.round, ") if tag == "Waiting" else ("", "")
        start = src.index("    on Office.Pay {", src.index("  in " + tag + "("))
        if double:
            src = src[:start] + src[start:].replace(
                "when left > 0 ->", f"when left > 7800 -> {tag}({prev}left = left - 2)\n"
                "      when left > 0 and left <= 7800 ->", 1)
            src = src.replace(f"contract Pay{tag} {{", f"""contract Double{tag} {{
  in {tag} on Office.Pay when state.left > 7800
  must commit {tag}({old}left = state.left - 2) requests exactly []
}}
contract Pay{tag} {{""").replace(
                f"in {tag} on Office.Pay when state.left > 0\n",
                f"in {tag} on Office.Pay when state.left > 0 and state.left <= 7800\n")
        for i, name in enumerate(names, 1):
            bound = 10000 - i
            src = src[:start] + f"""    on Office.{name} {{
      when left <= {bound} -> {tag}({prev}left = left + {i})
      else -> reject Limit
    }}
""" + src[start:]
            src += f"""contract {name}{tag} {{
  in {tag} on Office.{name} when state.left <= {bound}
  must commit {tag}({old}left = state.left + {i}) requests exactly []
}}
contract {name}{tag}Full {{
  in {tag} on Office.{name} when state.left > {bound} must reject Limit
}}
"""
    if reversible:
        src += "\nundo {\n" + "".join(f"  reversible in {t} on Office.Pay\n" for t in tags) + "}\n"
    if hole:
        src = (src.replace("left <= 7800 ->", "left <= 7800 and left != 7790 ->")
               .replace("state.left <= 7800\n", "state.left <= 7800 and state.left != 7790\n")
               .replace("state.left == 0 must", "state.left == 0 or state.left == 7790 must"))
    return src


def replay(a, b, values, reversible, steps):
    # All requests, including the undo frames, are built without consulting the search.
    for side, plan, tag in (("before", pack(a), "Waiting"), ("after", pack(b), "Initial")):
        requests, stack = [], []
        for i, value in enumerate(values):
            fields = dict(left=value)
            if tag == "Waiting":
                fields["round"] = 1
            event = "Office.Accept" if i == len(values)-1 else "Office.Pay"
            frame = dict(state=tag, fields=fields)
            requests.append(dict(frame, ageMs=300000, stack=stack, event=dict(port=event, fields={})))
            if reversible:
                stack = [frame] + stack
        replies = run(plan, *requests)
        assert all(r["decision"] == "commit" and r["fields"]["left"] == v
                   for r, v in zip(replies[:-1], values[1:]))
        if tag == "Waiting":
            assert replies[-1]["decision"] == "commit"
        else:
            assert replies[-1]["reason"] == "Manual"
        if steps:
            assert requests == [s[side + "Request"] for s in steps]
            assert replies == [s[side + "Reply"] for s in steps]


def check(tmp, roots=1, ports=0, last=False, reversible=True, first=False, double=False,
          hole=False, age=300000, start=None):
    a, b = write(tmp, *(source(src, ports, last, reversible, double, hole)
                        for src in (before, manual)))
    if start is None:
        start = 7840 if double else 7785 if reversible else 8123
    vals = list(range(7000, 7000+roots-1))
    idx = 0 if first else len(vals)
    vals.insert(idx, start)
    data = population([case(f"A{i}", "Waiting", age, round=1, left=v) for i, v in enumerate(vals)])
    coverage = ports == 32
    missed = baseline and (roots >= 64 or (last and ports >= 8) or double)
    values = (list(range(start, 7800, -2)) + list(range(7800, 7772, -1)) if double
              else list(range(start, 7772, -1)))
    stopped = hole or age > 300000 or len(values) > 512
    code = 3 if coverage or missed or stopped else 1
    r = json.loads(call("migrate", "--json", "--review", "-", "--map", change, a, b,
                        rows=[data], code=code))
    label = (roots, idx, ports, "last" if last else "first", start, age, hole)
    assert "replacement" not in r and r["status"] == ("retained" if code == 1 else "inconclusive")
    if coverage:
        assert r["diagnostics"][0]["code"] == "coverage" and "search" not in r
        print(*label, "coverage")
        return
    assert r["installed"] is r["certified"] is False
    s = r["search"]
    loops = s.get("loopQueries", 0)
    assert not s["solverFailed"] and loops <= s["queries"] <= s["maxQueries"] == 512
    if not baseline:
        assert s["ordinaryQueries"] + loops == s["queries"] and s["replayDeclined"] == 0
    steps = r.get("witness", {}).get("steps", [])
    print(*label, r["status"], s["queries"], loops, len(steps))
    if code == 3:
        assert "witness" not in r
    if hole:
        if not baseline:
            assert s["pairQueries"] > 0
        for plan, tag in ((pack(a), "Waiting"), (pack(b), "Initial")):
            fields = dict(left=7790)
            if tag == "Waiting":
                fields["round"] = 1
            reply, = run(plan, dict(state=tag, fields=fields, ageMs=age, stack=[], event="Office.Pay"))
            assert reply["reason"] == "Paid" and reply["fields"] == fields
        return
    if age > 300000:
        assert loops == 0
        return
    if code == 1:
        assert r["rootCaseId"] == f"A{idx}" and len(steps) == s["expandedSteps"] == len(values)
        assert all(x["afterMs"] == 0 for x in steps)
        if double:
            assert s["repeatedRuns"] == [(start-7800)//2, 27] and 0 < s["pairQueries"] <= 32
    replay(a, b, values, reversible, steps)


def expiry(tmp):
    # The repeated payments must still be on time. Expiry is a separate
    # turn one millisecond after the final payment.
    a, b = write(tmp, *(source(src, 0, False, False, True) for src in (before, changed_expiry())))
    row = case("A", "Waiting", 300000, round=1, left=7840)
    held = mapped(a, change, b, population([row]), 1)
    assert held["search"]["repeatedRuns"] == [20, 27]
    steps = held["witness"]["steps"]
    assert [s["afterMs"] for s in steps] == [0] * 47 + [1]
    assert steps[-1]["event"] == "wake"
    for side, round_no in (("before", 1), ("after", 2)):
        assert steps[-1][side+"Reply"]["requests"] == [
            dict(port="Clerk.Escalate", fields=dict(round=round_no))]
    verify_both(a, b, row, steps)


def study(tmp):
    print("roots index extra accept start age hole status questions counted calls")
    for n in ([1, 8, 20, 64, 80, 128] if full else [64]):
        check(tmp, roots=n)
    if full:
        check(tmp, roots=20, first=True)
        check(tmp, roots=64, last=True)
    for rev in (True, False):
        for last in (False, True):
            ports = [8, 12, 24] if full else [8]
            if full and (rev or not last):
                ports += [3]
            if full and not last:
                ports += ([1] if rev else []) + [32]
            for count in ports:
                check(tmp, ports=count, last=last, reversible=rev)
    for opts in ({}, {"hole": True}, {"age": 300001}, {"start": 8768}, {"start": 8770}):
        check(tmp, reversible=False, double=True, **opts)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as path:
        study(Path(path))
        if not baseline:
            expiry(Path(path))
