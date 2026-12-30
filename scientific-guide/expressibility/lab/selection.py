"""One receiver, legal selection and adversarial hidden outcomes.

An absent request is physically excluded. An admitted request with an empty
menu is impossible to answer. A listed action needs at least one successor.
"""
from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
from realize import Answer, Inconclusive, NO, OK, Table

Block = frozenset[str]
Menu = dict[Answer, Block]


@dataclass
class Game:
    readout: dict[str, str]
    entry: dict[str, Block]
    requests: dict[str, dict[str, Menu]]
    silent: dict[str, Block]

    def __post_init__(self):
        worlds = self.readout.keys()
        if not self.entry or any(not b or not b <= worlds for b in self.entry.values()):
            raise ValueError("Missing or undefined initial worlds")
        if self.requests.keys() != worlds or not self.silent.keys() <= worlds:
            raise ValueError("Incorrect world set")
        if any(not b <= worlds for b in self.silent.values()):
            raise ValueError("Unknown hidden destination")
        for row in self.requests.values():
            if any(not b <= worlds for m in row.values() for b in m.values()):
                raise ValueError("Unknown destination")


def choose(g, block, family):
    """Choose one action per admitted observation, or report its obstacle."""
    if len({g.readout[x] for x in block}) != 1:
        return None, "incompatible readouts"
    if any(not g.silent.get(x, frozenset()) <= block for x in block):
        return None, "hidden step escapes"
    cells = {}
    for e in sorted({e for x in block for e in g.requests[x]}):
        menus = [g.requests[x][e] for x in sorted(block) if e in g.requests[x]]
        for o in menus[0]:
            if not all(menu.get(o) for menu in menus):
                continue
            successors = frozenset().union(*(menu[o] for menu in menus))
            if not o.commit:
                if successors <= block:
                    cells[e] = o, block
                    break
            else:
                target = next((b for b in family if successors <= b), None)
                if target is not None:
                    cells[e] = o, target
                    break
        else:
            return None, ("no safe answer", e)
    return cells, None


def solve(g, limit=4095):
    """Return a witness table or None, with the successive deletion rounds."""
    if 2 ** len(g.readout) - 1 > limit:
        raise Inconclusive("selection would exceed the candidate block limit")
    family = [frozenset(c) for n in range(1, len(g.readout)+1)
              for c in combinations(g.readout, n)]
    removed = []
    while True:
        rows, bad = {}, {}
        for b in family:
            row, obstacle = choose(g, b, family)
            if obstacle is None:
                rows[b] = row
            else:
                bad[b] = obstacle
        if not bad:
            break
        removed.append(bad)
        family = list(rows)
    entry = {}
    index = {b: i for i, b in enumerate(family)}
    for h, worlds in g.entry.items():
        first = next((b for b in family if worlds <= b), None)
        if first is None:
            return None, removed
        entry[h] = index[first]
    table = Table(entry, [g.readout[min(b)] for b in family],
                  [{e: (o, index[t]) for e, (o, t) in rows[b].items()} for b in family])
    if not valid(g, table):
        raise AssertionError("selection failed independent replay")
    return table, removed


def valid(g, t):
    """Check all reachable world and memory pairs, without enumerating blocks."""
    queue = deque((x, t.entry[h]) for h, b in g.entry.items() for x in b)
    seen = set()
    while queue:
        x, s = queue.popleft()
        if (x, s) in seen:
            continue
        seen.add((x, s))
        if g.readout[x] != t.mode[s]:
            return False
        for y in g.silent.get(x, ()):
            queue.append((y, s))
        for e, menu in g.requests[x].items():
            o, u = t.at(s, e)
            if not menu.get(o) or (not o.commit and u != s):
                return False
            queue.extend((y, u) for y in menu[o])
    return True


def two_desks():
    # One notice must come from an eligible desk. Each sees only its own
    # eligibility. The other desk's eligibility is hidden, including at entry.
    cases = {"A": (1, 0), "B": (0, 1), "C": (1, 1)}
    legal = {x: [(i, 1-i) for i in (0, 1) if i <= a and 1-i <= b]
             for x, (a, b) in cases.items()}
    for role in (0, 1):
        tagged = {x: {"Eligible" if bits[role] else "Ineligible":
                  {Answer(True, ("Send",) if reply[role] else ()): frozenset((x,))
                   for reply in legal[x]}} for x, bits in cases.items()}
        projected = Game(dict.fromkeys(cases, ""), {"new": frozenset(cases)}, tagged, {})
        if solve(projected)[0] is None:
            raise AssertionError("each projection has a safe selection")
    # No later memory can repair an impossible first step.
    for a0, a1, b0, b1 in product((0, 1), repeat=4):
        if all(((a0, a1)[a], (b0, b1)[b]) in legal[x] for x, (a, b) in cases.items()):
            raise AssertionError("joint local choices succeeded")
    print("Two desks: both projections admit selection. All 16 joint strategies fail.")


def checks():
    two_desks()
    # Direct filing can silently select a letter or a portal notice. Referral
    # guarantees a letter. The later notice must use the chosen channel.
    direct, refer, letter, portal = (Answer(True, (w,)) for w in ("Direct", "Refer", "Letter", "Portal"))
    routes = {direct: frozenset("LH"), refer: frozenset("L")}
    g = Game(dict.fromkeys("SLH", ""), {"new": frozenset("S")},
             {"S": {"File": routes}, "L": {"Notice": {letter: frozenset("L")}},
              "H": {"Notice": {portal: frozenset("H")}}}, {})
    t, _ = solve(g)
    if t is None or t.at(t.entry["new"], "File")[0] != refer:
        raise AssertionError("unsafe direct filing")
    del routes[refer]
    t, rounds = solve(g)
    if t is not None or len(rounds) != 2 or frozenset("S") not in rounds[1]:
        raise AssertionError("missing delayed failure")
    print("Selection: referral wins. Direct alone loses after two deletion rounds.")

    # A refused attempt consumes the only free retry in the outside world.
    # A read-only answer cannot update local memory. A recording action can.
    g = Game(dict.fromkeys("12", ""), {"new": frozenset("1")},
             {"1": {"Try": {NO: frozenset("2")}}, "2": {"Try": {OK: frozenset("2")}}}, {})
    if solve(g)[0] is not None:
        raise AssertionError("refusal used as memory")
    g.requests["1"]["Try"] = {Answer(True, ("Retry",)): frozenset("2")}
    if solve(g)[0] is None:
        raise AssertionError("recording retry should suffice")

    # Three nonempty blocks bound memory for two worlds. The single entry row
    # can be renamed 0. Pad missing rows arbitrarily. Each cell has four choices.
    tables = [Table({"new": 0}, [""]*3,
                    [{"Try": (NO, i) if u < 0 else (OK, u)} for i, u in enumerate(dsts)])
              for dsts in product(range(-1, 3), repeat=3)]
    targets = [frozenset(s) for s in ("", "1", "2", "12")]
    positive = count = 0
    for a, b, c, d in product(targets, repeat=4):
        for start in targets[1:]:
            g = Game(dict.fromkeys("12", ""), {"new": start},
                     {"1": {"Try": {NO:a, OK:b}}, "2": {"Try": {NO:c, OK:d}}}, {})
            possible = solve(g)[0] is not None
            if possible != any(valid(g, t) for t in tables):
                raise AssertionError(g)
            positive += possible
            count += 1
    print(f"Selection: {positive} of {count} games realizable. Direct table enumeration agrees.")


if __name__ == "__main__":
    checks()
