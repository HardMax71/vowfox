"""Distributed safety synthesis for a finite joint reply contract.

A positive row-bounded result implements arbitrarily many rounds. A negative
result concerns just the requested sizes. With a horizon instead of sizes we
test unrestricted writable histories. Only failure is definitive in this mode.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product
from realize import Inconclusive

Symbol = str
Vector = tuple[Symbol | None, ...]


@dataclass(frozen=True)
class Trial:
    raw: str
    ports: Vector
    # Missing replies are illegal. Permitted replies with no successor fail too.
    post: dict[Vector, tuple[str, ...]]


@dataclass
class Task:
    # Each entry consists of a world and a vector of local signals.
    entries: tuple[tuple[str, tuple[str, ...]], ...]
    rows: dict[str, tuple[Trial, ...]]
    displays: dict[str, tuple[str, ...]]
    # Each role has a finite reply alphabet and a subset that permits writes.
    alphabet: tuple[tuple[str, ...], ...]
    writable: tuple[frozenset[str], ...]

    def __post_init__(self):
        n = len(self.alphabet)
        if not n or not self.entries or len(self.writable) != n:
            raise ValueError("Empty interface or mismatched arity")
        for a, w in zip(self.alphabet, self.writable):
            if not a or None in a or len(set(a)) != len(a) or not w.issubset(a):
                raise ValueError("Invalid answer alphabet")
        if self.displays.keys() != self.rows.keys():
            raise ValueError("Missing world")
        for x, h in self.entries:
            if x not in self.rows or len(h) != n:
                raise ValueError("Invalid initial state")
        for x, row in self.rows.items():
            if len(self.displays[x]) != n or len({a.raw for a in row}) != len(row):
                raise ValueError("Invalid display or duplicate raw attempt")
            for a in row:
                if len(a.ports) != n:
                    raise ValueError("Invalid port count")
                for o, ys in a.post.items():
                    if len(o) != n or not set(ys).issubset(self.rows):
                        raise ValueError("Invalid successor or reply count")
                    for i, (e, v) in enumerate(zip(a.ports, o)):
                        if (e is None) != (v is None) or (e is not None and v not in self.alphabet[i]):
                            raise ValueError("Incompatible reply")


@dataclass(frozen=True)
class Scope:
    # Exactly one of these two resource bounds is finite.
    sizes: tuple[int, ...] | None = None
    horizon: int | None = None

    def validate(self, g):
        if self.sizes is None:
            if self.horizon is None or self.horizon < 1:
                raise ValueError("Provide positive sizes or a positive horizon")
        elif self.horizon is not None or len(self.sizes) != len(g.alphabet) or min(self.sizes) < 1:
            raise ValueError("Provide one positive row count per site and no horizon")


@dataclass(frozen=True)
class Failure:
    entry: int
    # Actual raw attempts and adversarial world successors on this path.
    path: tuple[tuple[str, str], ...]
    # None denotes an incorrect display, otherwise a disputed raw attempt.
    final: str | None


@dataclass(frozen=True)
class Split:
    variable: tuple
    # One branch for each value in the finite domain of this local variable.
    cases: dict


@dataclass
class Witness:
    # Undefined cells are unreachable. Any well-typed default can fill them.
    cells: dict
    positions: int


def domain(g, scope, key):
    kind, i, *args = key
    if kind == "mode":
        return tuple(sorted({r[i] for r in g.displays.values()}))
    if kind == "entry":
        return tuple(range(scope.sizes[i]))
    if kind != "decision":
        raise ValueError("Unknown table variable")
    s, _ = args
    if scope.sizes is None:
        return tuple((o, None) for o in g.alphabet[i])
    return tuple((o, t) for o in g.alphabet[i]
                 for t in (range(scope.sizes[i]) if o in g.writable[i] else (s,)))


def boot(scope, cells, signal):
    if scope.sizes is None:
        return tuple((h, ()) for h in signal)
    return tuple(cells["entry", i, h] for i, h in enumerate(signal))


def evaluate(g, scope, cells, s, trial):
    out, successor = [], list(s)
    for i, e in enumerate(trial.ports):
        if e is None:
            out.append(None)
            continue
        o, t = cells["decision", i, s[i], e]
        out.append(o)
        if o in g.writable[i]:
            if scope.sizes is None:
                h, word = s[i]
                t = (h, word + (e,))
            successor[i] = t
    return tuple(out), tuple(successor)


def explore(g, scope, cells):
    # Breadth first. The earliest visit leaves the longest remaining horizon.
    queue, seen = deque(), set()
    for j, (x, signals) in enumerate(g.entries):
        queue.append((x, boot(scope, cells, signals), j, ()))
    while queue:
        x, s, j, path = queue.popleft()
        if (x, s) in seen:
            continue
        seen.add((x, s))
        for i, mode in enumerate(g.displays[x]):
            if cells["mode", i, s[i]] != mode:
                return Failure(j, path, None)
        for trial in g.rows[x]:
            out, t = evaluate(g, scope, cells, s, trial)
            targets = trial.post.get(out)
            if not targets:
                return Failure(j, path, trial.raw)
            if scope.horizon is None or len(path) + 1 < scope.horizon:
                for y in targets:
                    queue.append((y, t, j, path + ((trial.raw, y),)))
    return Witness(dict(cells), len(seen))


def solve(g, scope, budget=100000):
    """Split only on tables actually consulted. Each failed path rules out
    every completion below it, since no unassigned variable affects the path.
    """
    scope.validate(g)
    calls, cells = 0, {}

    def visit():
        nonlocal calls
        calls += 1
        if calls > budget:
            raise Inconclusive("Reached the distributed search budget")
        try:
            return explore(g, scope, cells)
        except KeyError as missing:
            key, = missing.args
        branches = {}
        for value in domain(g, scope, key):
            cells[key] = value
            child = visit()
            del cells[key]
            if isinstance(child, Witness):
                return child
            branches[value] = child
        return Split(key, branches)

    return visit()


def refutes(g, scope, proof):
    """Replay the finite cover of losing paths. Does not run the search."""
    scope.validate(g)

    def visit(node, cells):
        if isinstance(node, Split):
            k = node.variable
            return (k not in cells and set(node.cases) == set(domain(g, scope, k))
                    and all(visit(v, {**cells, k: d}) for d, v in node.cases.items()))
        if not isinstance(node, Failure) or not 0 <= node.entry < len(g.entries):
            return False
        if scope.horizon is not None and len(node.path) >= scope.horizon:
            return False
        x, signals = g.entries[node.entry]
        states = boot(scope, cells, signals)
        for raw, y in node.path:
            a = next(a for a in g.rows[x] if a.raw == raw)
            o, states = evaluate(g, scope, cells, states, a)
            if y not in a.post.get(o, ()):
                return False
            x = y
        if node.final is None:
            return any(cells["mode", i, states[i]] != d for i, d in enumerate(g.displays[x]))
        a = next(a for a in g.rows[x] if a.raw == node.final)
        o, _ = evaluate(g, scope, cells, states, a)
        return not a.post.get(o)

    try:
        return visit(proof, {})
    except (StopIteration, KeyError, TypeError, IndexError, ValueError):
        return False


def desks(channel):
    """Two eligibility bits. The right desk may learn the left bit before
    issuance (writable or read-only), on issuance, or never.
    """
    bits = {"L": (1, 0), "R": (0, 1), "LR": (1, 1)}
    prior = channel in ("record", "refuse")
    initial, rows = [], {}
    for x, (l, r) in bits.items():
        signal = (None, "left" + str(l)) if prior else (None, None)
        receipt = (None, "read") if prior else (None, None)
        initial.append(Trial("screen" + x, signal, {receipt: (x,)}))
        right = str(r) + ("left" + str(l) if channel == "live" else "")
        menu = {}
        if l:
            menu["send", "skip"] = ("start",)
        if r:
            menu["skip", "send"] = ("start",)
        rows[x] = (Trial("issue", (str(l), right), menu),)
    rows["start"] = tuple(initial)
    ordinary = ("send", "skip")
    right_actions = (*ordinary, "read") if prior else ordinary
    return Task((("start", ("new", "new")),), rows, dict.fromkeys(rows, ("", "")),
                (ordinary, right_actions),
                (frozenset(ordinary), frozenset(right_actions if channel == "record" else ordinary)))


def tiny_graph(mask, law):
    """Two worlds, one raw trial per world, and four permitted response pairs.
    Bit mask chooses the menu at each world, law fixes the transition family.
    """
    menus = {}
    for x in range(2):
        menu = {}
        for j in range(4):
            if not (mask >> (4*x+j)) & 1:
                continue
            u, v = divmod(j, 2)
            worlds = ((x,), (1-x,), (0, 1), ((x + u + v) % 2,))[law]
            menu[str(u), str(v)] = tuple(map(str, worlds))
        menus[str(x)] = (Trial("call", ("q", "q"), menu),)
    return Task((("0", ("h", "h")),), menus, dict.fromkeys(menus, ("", "")),
                (("0", "1"),)*2, (frozenset(("1",)),)*2)


def brute_census():
    # A separate integer interpreter computes every strategy's exact demand
    # mask under each world law *before* selecting the allowed response pairs.
    # Initial rows can be renamed 0 independently. 0 replies freeze the row.
    def machines(k):
        return list(product(range(-1, k), repeat=k))

    def demands(a, b, law):
        seen, todo, mask = set(), [(0, 0, 0)], 0
        while todo:
            x, s, t = todo.pop()
            if (x, s, t) in seen:
                continue
            seen.add((x, s, t))
            l, r = a[s], b[t]
            send_l, send_r = l != -1, r != -1
            mask |= 1 << (4*x + 2*send_l + send_r)
            if law == 0:
                targets = [x]
            elif law == 1:
                targets = [1-x]
            elif law == 2:
                targets = [0, 1]
            else:
                targets = [x ^ int(send_l != send_r)]
            for y in targets:
                todo.append((y, l if send_l else s, r if send_r else t))
        return mask

    counts = {}
    for kl, kr in product((1, 2), repeat=2):
        scope, totals = Scope((kl, kr)), []
        for law in range(4):
            full = {demands(a, b, law) for a, b in product(machines(kl), machines(kr))}
            accepted = 0
            for mask in range(256):
                g = tiny_graph(mask, law)
                result = solve(g, scope)
                if isinstance(result, Witness):
                    accepted += 1
                elif not refutes(g, scope, result):
                    raise AssertionError("Invalid negative certificate")
                if isinstance(result, Witness) != any((m & mask) == m for m in full):
                    raise AssertionError((kl, kr, law, mask))
            totals.append(accepted)
        counts[kl, kr] = tuple(totals)
    print("Distributed census: 4,096 comparisons agree. Counts per 256:", counts)


def checks():
    for channel, sizes, expected in (("live", (1, 1), True),
                                      ("record", (1, 1), False),
                                      ("record", (2, 1), False),
                                      ("record", (1, 2), True)):
        g, scope = desks(channel), Scope(sizes)
        result = solve(g, scope)
        if isinstance(result, Witness) != expected:
            raise AssertionError((channel, sizes, result))
        if expected:
            print(f"Two desks {channel}, sizes {sizes}: safe over {result.positions} reached pairs.")
        elif not refutes(g, scope, result):
            raise AssertionError("Unverified budget obstruction")
        else:
            print(f"Two desks {channel}, sizes {sizes}: no implementation at this budget.")
    for channel in ("none", "refuse"):
        g = desks(channel)
        if not isinstance(solve(g, Scope(horizon=1)), Witness):
            raise AssertionError("Planning phase alone should be safe")
        scope = Scope(horizon=2)
        proof = solve(g, scope)
        if not refutes(g, scope, proof):
            raise AssertionError("Unverified structural obstruction")
        if refutes(g, scope, Split(proof.variable, {})):
            raise AssertionError("Incomplete negative certificate accepted")
        print(f"Two desks {channel}: all memories ruled out on the second attempt.")
    # Distinct start signals may decode into different required displays.
    # Empty successor lists must never satisfy an admitted request.
    g = Task((("X", ("x",)), ("Y", ("y",))),
             {x: (Trial("check", ("check",), {("ok",): (x,)}),) for x in ("X", "Y")},
             {"X": ("x",), "Y": ("y",)}, (("ok",),), (frozenset(),))
    if not refutes(g, Scope((1,)), solve(g, Scope((1,)))):
        raise AssertionError("Insufficient entry memory")
    if not isinstance(solve(g, Scope((2,))), Witness):
        raise AssertionError("Two rows suffice")
    g.rows["X"][0].post[("ok",)] = ()
    if not refutes(g, Scope(horizon=1), solve(g, Scope(horizon=1))):
        raise AssertionError("Nonproductive allowed answer")
    try:
        solve(g, Scope((2,)), budget=1)
    except Inconclusive:
        pass
    else:
        raise AssertionError("Budget exhaustion")
    brute_census()



def tick_task():
    """The initial mode is hidden. Inactive ticks are completely unobserved."""
    def both(y):
        return Trial("both", ("tick", "tick"), {("record", "record"): (y,)})

    def right(y):
        return Trial("right", (None, "tick"), {(None, "record"): (y,)})

    equal = Trial("ask", ("ask", "ask"), {("0", "0"): ("stop",), ("1", "1"): ("stop",)})
    opposite = Trial("ask", ("ask", "ask"), {("0", "1"): ("stop",), ("1", "0"): ("stop",)})
    rows = {"equal": (both("equal"), equal),
            "double": (both("half"), equal, right("odd")),
            "half": (right("double"),),
            "odd": (opposite,),
            "stop": ()}
    return Task((("equal", ("h", "h")), ("double", ("h", "h"))),
                rows, dict.fromkeys(rows, ("", "")), (("record", "0", "1"),)*2,
                (frozenset(("record",)),)*2)


def ticks():
    g = tick_task()
    tested = []
    for k in (1, 2):
        bound = Scope(sizes=(k, k))
        proof = solve(g, bound)
        if not refutes(g, bound, proof):
            raise AssertionError("Missing tick refutation")
        tested.append(k)
    # Test the infinite recipe on the actual graph using only the local history.
    limit = 64
    table = {}
    for i, n in product(range(2), range(limit)):
        row = ("h", ("tick",)*n)
        table["mode", i, row] = ""
        table["decision", i, row, "tick"] = ("record", None)
        table["decision", i, row, "ask"] = (str(n.bit_count() % 2), None)
    if not isinstance(explore(g, Scope(horizon=limit), table), Witness):
        raise AssertionError("Digit parity strategy failed")
    # Independent synthesis can also fit finite prefixes without this recipe.
    for depth in range(1, 9):
        if not isinstance(solve(g, Scope(horizon=depth)), Witness):
            raise AssertionError(depth)
    print(f"Tick schedules: budget {tested} per site refuted. Horizons 1..8 synthesized."
          f" Binary digit parity passed through {limit} positions.")


if __name__ == "__main__":
    checks()
    ticks()
