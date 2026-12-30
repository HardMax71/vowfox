"""Recover one bounded countdown from a table with arbitrary private row numbers.

No phase names, counter fields, source histories or access to the transition
generator enter the factoring algorithm. A failure is grammar-relative.
"""
from collections import deque
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
import argparse
import json
import random
import re
import subprocess

from realize import Answer, Inconclusive, NO, Table


@dataclass(frozen=True)
class Arm:
    reply: Answer
    dest: int
    change: int                 # 0 or -1. No counter on a terminal.


@dataclass
class Factor:
    entry: tuple[int, int]
    limit: int
    alphabet: list[str]
    terminals: set[int]
    coordinates: list[tuple[int, int]]
    rules: dict[tuple[int, str], tuple[Arm, Arm]]  # last unit, other units
    meter: str
    exit: int

    def apply(self, pair, e):
        tag, n = pair
        a = self.rules[tag,e][int(n > 1)]
        return a.reply, (a.dest, 0 if a.dest in self.terminals else n + a.change)


def levels(t, absorbing, meter, exit_row):
    """Distance to an absorbing row, charging one for each meter request."""
    n = len(t.cells)
    back = [[] for _ in range(n)]
    for s, row in enumerate(t.cells):
        for e, (_, dst) in row.items():
            back[dst].append((s, int(e == meter)))
    distance = [n+1] * n
    distance[exit_row] = 0
    q = deque([exit_row])
    while q:
        j = q.popleft()
        for i, cost in back[j]:
            d = distance[j]+cost
            if distance[i] > d:
                distance[i] = d
                (q.append if cost else q.appendleft)(i)
    for s in absorbing:
        distance[s] = 0
    limit = max(distance)
    if limit < 2 or limit > n or any(not v and i not in absorbing for i,v in enumerate(distance)):
        raise Inconclusive("missing nonzero distance to exit")
    return distance


def refine(t, alphabet, absorbing, meter):
    n = len(t.cells)
    # The unmetered submachine must distinguish the control phases on its own.
    colors = [(s+1 if s in absorbing else 0) for s in range(n)]
    free = [e for e in alphabet if e != meter]
    while True:
        index, new = {}, []
        for s, row in enumerate(t.cells):
            k = (colors[s], tuple((row[e][0], colors[row[e][1]]) for e in free))
            new.append(index.setdefault(k, len(index)))
        if colors == new:
            break
        colors = new
    return colors


def alignments(distance, budget):
    """Try bijections at every level except level one, up to phase renaming."""
    layer = [[] for _ in range(max(distance)+1)]
    for i,r in enumerate(distance):
        layer[r].append(i)
    m = len(layer[1])
    if not m or any(len(xs) != m for xs in layer[1:]):
        return
    count = 1
    for _ in layer[2:]:
        for j in range(2,m+1):
            count *= j
            if count > budget:
                raise Inconclusive("too many relative layer permutations")
    if count > budget:
        raise Inconclusive("alignment search disabled")
    colors = [0] * len(distance)
    for q,s in enumerate(layer[0],m):
        colors[s] = q
    if m == 1:
        yield colors
        return
    for rest in product(permutations(range(m)), repeat=len(layer)-2):
        for xs,perm in zip(layer[1:],(range(m),*rest)):
            for i,c in zip(xs,perm):
                colors[i] = c
        yield colors


def check_layout(t, alphabet, absorbing, meter, exit_row, distance, colors):
    n = len(t.cells)
    limit = max(distance)
    terminals = {colors[s] for s in absorbing}
    coords = list(zip(colors,distance))
    live = set(colors) - terminals
    if len(set(coords)) != n or len(live)*limit + len(terminals) != n:
        raise Inconclusive("missing or repeated coordinate")
    candidates = {}
    for s, row in enumerate(t.cells):
        tag, level = coords[s]
        for e, (reply, dst) in row.items():
            target, new_level = coords[dst]
            shift = 0 if target in terminals else new_level - level
            if shift and (e != meter or shift != -1):
                raise Inconclusive("update outside countdown grammar")
            key = tag, e, level > 1
            arm = Arm(reply, target, shift)
            if candidates.setdefault(key, arm) != arm:
                raise Inconclusive("behavior varies within a guard cell")
    rules = {}
    for tag,e in product(sorted(set(colors)),alphabet):
        first = candidates[tag,e,False]
        rules[tag,e] = first, candidates.get((tag,e,True), first)
    entry, = t.entry.values()
    return Factor(coords[entry],limit,alphabet,terminals,coords,rules,meter,colors[exit_row])


class NoLayout(Exception):
    """Only excludes the specified complete, distance-based countdown profile."""


def discover(t, budget=4096):
    if not t.cells or len(t.entry) != 1 or any(t.mode):
        raise Inconclusive("needs one entry and no readout")
    alphabet = sorted(t.cells[0])
    if not alphabet or any(row.keys() != t.cells[0].keys() for row in t.cells):
        raise Inconclusive("needs a total table")
    if any(not a.commit and s != dst for s,row in enumerate(t.cells) for a,dst in row.values()):
        raise ValueError("refusal changes memory")
    absorbing = [s for s,row in enumerate(t.cells) if all(dst == s for _,dst in row.values())]
    skipped = False
    for fast in (True,False):
        for e,exit_row in product(alphabet,absorbing):
            try:
                distance = levels(t,absorbing,e,exit_row)
            except Inconclusive:
                continue
            options = ([refine(t,alphabet,absorbing,e)] if fast
                       else alignments(distance,budget))
            try:
                for colors in options:
                    try:
                        f = check_layout(t,alphabet,absorbing,e,exit_row,distance,colors)
                    except Inconclusive:
                        continue
                    for s,row in enumerate(t.cells):
                        for event,(answer,dst) in row.items():
                            if f.apply(f.coordinates[s],event) != (answer,f.coordinates[dst]):
                                raise AssertionError((s,event))
                    return f
            except Inconclusive:
                skipped = True
    if skipped:
        raise Inconclusive("alignment limit reached for at least one candidate")
    raise NoLayout("no realization in the distance-based countdown profile")


def source(f):
    """Render a deliberately narrow single-process witness for the release."""
    tags = sorted(set(q for q,r in f.coordinates))
    work = sorted({w for arms in f.rules.values() for arm in arms for w in arm.reply.work})
    if any(not re.fullmatch("[A-Z][A-Za-z0-9]*", a) for a in f.alphabet + work):
        raise Inconclusive("needs typed name mapping")
    if any(not a.reply.commit and a.reply != NO for arms in f.rules.values() for a in arms):
        raise Inconclusive("renderer expects Unavailable as the only refusal")
    def record(tag, arg):
        return "R"+str(tag) + ("" if tag in f.terminals else f"(left{arg})")
    lines = ["module Study.Inferred", "key CaseId", f"type Count = Int[1..{f.limit}]",
             "source Input = " + " | ".join(f.alphabet)]
    if work:
        lines.append("sink Work = " + " | ".join(work))
    lines += ["", "process Monitor by CaseId {",
              "  state " + " | ".join(record(q,": Count") for q in tags)]
    claims = ["contracts complete otherwise reject Unavailable"]
    def action(q, e, arm, guard=""):
        if not arm.reply.commit:
            return "reject Unavailable"
        if q is None:
            row = record(arm.dest, " = "+str(f.entry[1]+arm.change))
        else:
            row = record(arm.dest, " = left" + (" - 1" if arm.change else ""))
        req = ["Work."+x for x in arm.reply.work]
        owner = "fresh" if q is None else "R"+str(q)
        cond = "" if not guard else " when state."+guard
        claim = row.replace(" = left"," = state.left")
        claims.append(f"contract Route{len(claims)} {{ in {owner} on Input.{e}{cond} "
                      f"must commit {claim} requests exactly [{', '.join(req)}] }}")
        return row+"".join(" emit "+w for w in req)
    for e in f.alphabet:
        arm = f.rules[f.entry[0], e][int(f.entry[1]>1)]
        if arm.reply.commit:
            lines.append(f"  start Input.{e} -> " + action(None,e,arm))
    for q in tags:
        lines.append("  in " + record(q,"") + " {")
        for e in f.alphabet:
            a,b = f.rules[q,e]
            if a == b:
                if a.reply.commit:
                    lines.append(f"    on Input.{e} -> "+action(q,e,a))
            else:
                lines += [f"    on Input.{e} {{", "      when left == 1 -> "+action(q,e,a,"left == 1"),
                          "      else -> "+action(q,e,b,"left > 1"), "    }"]
        lines.append("  }")
    return "\n".join(lines+["  otherwise reject Unavailable", "}", "", *claims])+"\n"


def generated_clock(size):
    # Test fixture only. Forget the original structured state after enumeration.
    from clockcase import _step, REQUESTS
    todo = deque([("A",size)])
    ids = {todo[0]:0}
    cells = []
    while todo:
        s = todo.popleft()
        row = {}
        for e in REQUESTS:
            w, x = _step(s,e)
            if x not in ids:
                ids[x] = len(ids)
                todo.append(x)
            row[e] = (NO if w is None else Answer(True,(w,)),ids[x])
        cells.append(row)
    return Table({"Initial":0},[""] * len(cells),cells)


def scramble(t, seed):
    perm = list(range(len(t.cells)))
    random.Random(seed).shuffle(perm)
    rows = [None] * len(perm)
    for s,row in enumerate(t.cells):
        rows[perm[s]] = {e:(a,perm[d]) for e,(a,d) in row.items()}
    return Table({k:perm[v] for k,v in t.entry.items()}, t.mode, rows)


def test_cli(cli, t, f, path):
    def run(*cmd, data=None):
        p = subprocess.run([cli,*cmd],text=True,input=data,capture_output=True)
        if p.returncode:
            raise RuntimeError(p.stderr+p.stdout)
        return p.stdout
    if run("--version").strip() != "Vowfox v0.2.0":
        raise RuntimeError("wrong release")
    run("check","--strict",str(path))
    def rec(s):
        if s is None:
            return "fresh",{}
        q,n = f.coordinates[s]
        return "R"+str(q), ({"left":n} if n else {})
    cases = [(s,e) for s in [None,*range(len(t.cells))] for e in f.alphabet]
    data = "".join(json.dumps(dict(state=rec(s)[0],fields=rec(s)[1],ageMs=0,
                                  event="Input."+e))+"\n" for s,e in cases)
    rows = run("decide",str(path),"--batch","--input","-",data=data).splitlines()
    if len(rows) != len(cases):
        raise AssertionError(len(rows))
    for i,((s,e),line) in enumerate(zip(cases,rows),1):
        a = json.loads(line)
        o,d = t.at(t.entry["Initial"] if s is None else s,e)
        if (a["inputLine"] != i or a["status"] != "ok" or len(a["answers"]) != 1
            or a["stack"] or a["wakeInMs"] is not None
            or a["decision"] != ("commit" if o.commit else "reject")
            or a.get("reason","") != o.reason or (a["state"],a["fields"]) != rec(d if o.commit else s)
            or a["requests"] != [dict(port="Work."+w,fields={}) for w in o.work]):
            raise AssertionError((i,s,e,a,o,d))
    print(f"Inferred source: strict v0.2.0 acceptance and all {len(cases)} decisions agree.")


def checks(cli):
    from clockcase import process
    from realize import assess
    from emit import emit
    t = assess(process())[1]["Clock"]
    f = discover(t)
    saved = Path(__file__).with_name("inferred.fox")
    if saved.read_text() != source(f):
        raise AssertionError("saved source differs from reconstruction")
    if cli:
        test_cli(cli,t,f,saved)
        return
    print("Counter discovery: units, flat rows, flat cells, inferred tags, arms, source bytes")
    for n in (2,3,5,20,100,1000,10000):
        x = generated_clock(n)
        d = discover(scramble(x,n))
        arms = sum(1+int(a != b) for a,b in d.rules.values())
        if (d.meter,d.limit,arms) != ("Day",n,44):
            raise AssertionError((n,d.meter,d.limit,arms))
        print(n,len(x.cells),6*len(x.cells),len(d.rules)//6,arms,len(source(d).encode()))
    print(f"Clock: {len(emit(t).encode())} bytes flat, {len(source(f).encode())} bytes inferred.")
    # Two indistinguishable unmetered phases. Only Day discloses the phase.
    def example(flip):
        return Table({"Initial":0},[""] * 5,[
            {"Switch": (Answer(True),i^2), "Day": (Answer(True,("A" if i<2 else "B",)),
                                                   4 if i%2 else (i+1)^flip)}
            for i in range(4)] + [{"Switch":(NO,4),"Day":(NO,4)}])
    for flip in (0,2):
        t = example(flip)
        try:
            discover(t,0)
        except Inconclusive:
            pass
        else:
            raise AssertionError("unmetered observations should not separate the two phases")
        if discover(t,2).limit != 2:
            raise AssertionError("enumerating both alignments must succeed")
    # Reverse only the first layer's private numbering. Only the eighth
    # relative alignment respects the interior phase names and decrements.
    def index(q, n):
        return 2*(n-1)+(q ^ int(n == 1))
    cells = [{} for _ in range(9)]
    for q,n in product((0,1), range(1,5)):
        cells[index(q,n)] = {
            "Switch": (Answer(True),index(1-q,n)),
            "Day": (Answer(True,("A" if q == 0 else "B",)),8 if n == 1 else index(q,n-1))}
    cells[8] = {"Switch":(NO,8),"Day":(NO,8)}
    hidden = Table({"Initial":index(0,4)},[""]*9,cells)
    if [q for q,n in discover(hidden,8).coordinates] != [0,1,1,0,1,0,1,0,2]:
        raise AssertionError("missed last four-level alignment")
    wrong = example(0)
    wrong.cells[0]["Switch"] = (Answer(True), 3)
    wrong.cells[2]["Switch"] = (Answer(True), 1)
    # Two unmetered shortcuts collapse all distances to one.
    try:
        discover(wrong)
    except NoLayout:
        print("Counter discovery: both ambiguous layouts recovered, invalid profile excluded.")
    else:
        raise AssertionError("unexpected distance profile")
    # Inject a middle-tier answer that cannot be described by a last-unit test.
    mutant = generated_clock(20)
    s = next(i for i,row in enumerate(mutant.cells) if row["Day"][0].work == ("Tick",) and i > 5)
    mutant.cells[s]["Day"] = (Answer(True,("Bonus",)), mutant.cells[s]["Day"][1])
    try:
        discover(mutant)
    except Inconclusive:
        print("Counter discovery: additional midrange work remains inconclusive.")
    else:
        raise AssertionError("unexpected factorization")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli")
    checks(parser.parse_args().cli)
