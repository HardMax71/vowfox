"""Elimination of correlated helper messages with finite state.
The raw scenario is independent of every allowed message and receiver reply.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product
from realize import Answer, Inconclusive
from selection import Game, solve


@dataclass(frozen=True)
class Edge:
    observed: str
    dst: str
    # (private helper state, message, next private state)
    options: tuple[tuple[str, str, str], ...]


def available(initial, graph, limit):
    """Every raw path must have some transcript. Do not prescribe it yet."""
    seen = {initial}
    todo = deque([initial])
    while todo:
        x, keys = todo.popleft()
        if not keys:
            return False
        for edge in graph[x]:
            support = frozenset(d for q, _, d in edge.options if q in keys)
            if not support:
                return False
            target = edge.dst, support
            if target not in seen:
                if len(seen) >= limit:
                    raise Inconclusive("helper availability check reached its bound")
                seen.add(target)
                todo.append(target)
    return True


def reduce(initial, graph, writes, limit=12):
    """Build the safety game. The controller does not observe the tracked subset."""
    initial = (initial[0], frozenset(initial[1]))
    if not available(initial, graph, limit):
        raise ValueError("unavailable helper, include an explicit failure symbol")
    pending = deque([initial])
    names = {initial: "x0"}
    rows = {}
    while pending:
        x, possible = pending.popleft()
        ports = {}
        for edge in graph[x]:
            choices = {}
            for before, z, after in edge.options:
                if before in possible:
                    choices.setdefault(z, set()).add(after)
            # A previous message may have ruled out this continuation. It is
            # a losing choice for the emulator, not necessarily a missing channel.
            out = {}
            for z, support in choices.items():
                target = edge.dst, frozenset(support)
                if target not in names:
                    if len(names) >= limit:
                        raise Inconclusive("helper subset graph reached its bound")
                    names[target] = "x" + str(len(names))
                    pending.append(target)
                o = Answer(True, (z,)) if edge.observed in writes else Answer(False, reason=z)
                out[o] = names[target]
            ports.setdefault(edge.observed, []).append(out)
        row = {}
        for e, attempts in ports.items():
            # The same reply must be supported for every indistinguishable edge.
            row[e] = {o: frozenset(a[o] for a in attempts)
                      for o in attempts[0] if all(o in a for a in attempts)}
        rows[names[x, possible]] = row
    return Game(dict.fromkeys(rows, ""), {"start": frozenset(["x0"])}, rows, {})


def audit(initial, graph, writes, table):
    """Product with the original relation. No dependency on the reduced game."""
    q = deque([(initial[0], tuple(initial[1]), table.entry["start"])])
    seen = set()
    while q:
        x, keys, row = q.popleft()
        if (x, keys, row) in seen:
            continue
        seen.add((x, keys, row))
        for edge in graph[x]:
            e = edge.observed
            o, t = table.at(row, e)
            if o.commit != (e in writes) or (not o.commit and t != row):
                return False
            msg = o.work[0] if o.commit else o.reason
            after = {d for k, z, d in edge.options if k in keys and z == msg}
            if not after:
                return False
            q.append((edge.dst, tuple(sorted(after)), t))
    return True


def test(graph, writes, expected):
    init = "start", ["q"]
    t, _ = solve(reduce(init, graph, writes))
    if (t is not None) != expected or (t and not audit(init, graph, writes, t)):
        raise AssertionError((expected, t))


def checks():
    # The first snapshot may be either bit. The second agrees or disagrees,
    # according to a private, persistent property. Both marginals are free.
    both = (("q","0","0"), ("q","1","1"))
    equal = (("0","0","q"), ("1","1","q"))
    opposite = (("0","1","q"), ("1","0","q"))
    hidden = {"start": [Edge("Open", x, both) for x in ("L","R")],
              "L": [Edge("Read", "end", equal)], "R": [Edge("Read", "end", opposite)],
              "end": []}
    test(hidden, {"Open","Read"}, False)
    # First message is a real observation of a choice the caller sees later.
    # Offline each completed raw word has a witness. Online no first reply works.
    early = {"start": [Edge("Open", x, (("q",x,"q"),)) for x in ("L","R")],
             "L":[Edge("L","end",(("q","ok","q"),))],
             "R":[Edge("R","end",(("q","ok","q"),))], "end":[]}
    test(early, {"Open","L","R"}, False)
    # A previous request proves sufficient only when a record may be saved.
    learn = {"start":[Edge(x, x, (("q","ack","q"),)) for x in ("L","R")],
             "L":[Edge("Read","end",(("q","L","q"),))],
             "R":[Edge("Read","end",(("q","R","q"),))], "end":[]}
    test(learn, {"L","R","Read"}, True)
    test(learn, {"Read"}, False)
    # The simulated helper need not commit to which internal state produced
    # its message. Continuations distinguish private states after a common ack.
    alternative = {"start":[Edge("Open","next",(("q","ack","0"),("q","ack","1")))],
                   "next":[Edge("L","end",(("0","ok","0"),("1","other","1"))),
                           Edge("R","end",(("1","ok","1"),("0","other","0")))],
                   "end":[]}
    test(alternative, {"Open","L","R"}, True)
    # B is allowed on the first prefix, but only A can extend to Read.
    blocked = {"start":[Edge("Open","next",(("q","A","0"),("q","B","1")))],
               "next":[Edge("Read","end",(("0","ok","0"),))], "end":[]}
    test(blocked, {"Open","Read"}, True)
    blocked["next"] = [Edge("Read","end",())]
    try:
        reduce(("start",["q"]),blocked,{"Open","Read"})
    except ValueError as ex:
        if "unavailable helper" not in str(ex):
            raise
    else:
        raise AssertionError("an absent service was assumed available")
    print("Helper: correlations, foresight, read-only memory and private-state subsets checked.")

    # Each private scenario supplies an arbitrary nonempty two-bit language.
    # The raw first request is common. The second is common or reveals the
    # scenario. Independently enumerate the eight causal two-step policies.
    bits = "01"
    words = [a+b for a in bits for b in bits]
    languages = [tuple(w for i,w in enumerate(words) if mask & (1 << i))
                 for mask in range(1,16)]
    totals = [0,0]
    for left,right,split in product(languages,languages,[False,True]):
        g = {"start": [], "end":[]}
        for name, lang in (("L",left), ("R",right)):
            g["start"].append(Edge("Open",name,tuple(("q",w[0],w) for w in lang)))
            g[name] = [Edge(name if split else "Read", "end",
                            tuple((w,w[1],"q") for w in lang))]
        expected = any(a+b in left and a+(c if split else b) in right
                       for a,b,c in product(bits,repeat=3))
        test(g, {"Open","L","R","Read"}, expected)
        totals[int(split)] += expected
    print(f"Helper: 450 channels agree with direct policy enumeration, "
          f"{totals[0]} removable with a common second request and {totals[1]} with disclosure.")


if __name__ == "__main__":
    checks()
