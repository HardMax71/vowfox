"""Small exhaustive experiment for nondeterministic handoffs.

A row contains the successor sets for (event, reply) in row-major order.
Empty means disabled. The input is total when every event has some reply.
"""
from collections import Counter, deque
from itertools import product
from pathlib import Path
import sys


def require(ok, witness):
    if not ok:
        raise AssertionError(witness)


def successors(rows, group, label):
    return frozenset().union(*(rows[x][label] for x in group))


def observation(rows, starts):
    """Determinize on observed pairs and minimize the reachable partial DFA."""
    graph = {}
    pending = deque(starts)
    while pending:
        b = pending.popleft()
        if b in graph:
            continue
        targets = tuple(successors(rows, b, a) for a in range(len(rows[0])))
        graph[b] = targets
        pending.extend(d for d in targets if d and d not in graph)
    partition = dict.fromkeys(graph, 0)
    while True:
        ids = {}
        new = {}
        for b, row in graph.items():
            signature = tuple(partition.get(d, -1) for d in row)
            new[b] = ids.setdefault(signature, len(ids))
        if new == partition:
            break
        partition = new
    machine = {new[b]: tuple(new.get(d, -1) for d in row) for b, row in graph.items()}
    return machine, tuple(new[b] for b in starts)


def check_match(rows, starts, machine, entry):
    """Test the actual-world invariant against the minimized table."""
    pending = list((x, s) for b, s in zip(starts, entry) for x in b)
    visited = set()
    while pending:
        x, s = pending.pop()
        if (x, s) in visited:
            continue
        visited.add((x, s))
        for a, dest in enumerate(machine[s]):
            if bool(rows[x][a]) != (dest != -1):
                return False
            pending.extend((y, dest) for y in rows[x][a])
    return True


def conflict(rows, starts):
    """Return a shortest pair witness (group, prefix, worlds, label)."""
    seen = set()
    queue = deque((h, (), x, y) for h, b in enumerate(starts) for x, y in product(b, repeat=2))
    while queue:
        h, prefix, x, y = queue.popleft()
        if (x, y) in seen:
            continue
        seen.add((x, y))
        for a, (u, v) in enumerate(zip(rows[x], rows[y])):
            if bool(u) != bool(v):
                return h, prefix, (x, y), a
            queue.extend((h, prefix + (a,), j, k) for j, k in product(u, v))
    return None


def stable(machine, frozen):
    return all(row[a] in (-1, s) for s, row in machine.items() for a in frozen)


def winning(rows, events, outputs, frozen):
    """Eliminate blocks with no safe response. Return witnesses for survivors."""
    blocks = {frozenset(x for x in range(len(rows)) if m >> x & 1)
              for m in range(1, 1 << len(rows))}

    def possible(b, e):
        for o in range(outputs):
            a = e * outputs + o
            if all(rows[x][a] for x in b):
                after = successors(rows, b, a)
                for d in ([b] if a in frozen else blocks):
                    if after <= d:
                        return a, d
        return None

    while True:
        moves = {}
        for b in blocks:
            cells = tuple(possible(b, e) for e in range(events))
            if all(cells):
                moves[b] = cells
        if len(moves) == len(blocks):
            return moves
        blocks = set(moves)


def policy(rows, starts, frozen):
    """Independent enumeration for the two-world census.

    Try a constant-memory controller, then all two-memory controllers
    starting the two worlds in distinct rows, up to renaming. If both
    initial worlds start together, a common reply per event is already
    necessary, and repeating those replies in one row works forever.
    """
    for size in (1, 2):
        if size == 2 and len(starts) == 1:
            break
        roots = [(x, min(h, size-1)) for h, b in enumerate(starts) for x in b]
        options = []
        for s in range(size):
            for e in range(2):
                options.append([(a, t) for a in (2*e, 2*e+1)
                                if all(rows[x][a] for x, j in roots if j == s)
                                for t in range(size) if t == s or a not in frozen])
        for table in product(*options):
            todo = list(roots)
            seen = set()
            valid = True
            while todo and valid:
                x, s = todo.pop()
                if (x, s) in seen:
                    continue
                seen.add((x, s))
                for e in range(2):
                    a, t = table[2*s + e]
                    if not rows[x][a]:
                        valid = False
                        break
                    todo.extend((y, t) for y in rows[x][a])
            if valid:
                return size
    return None


def census():
    sets = [frozenset(x for x in (0, 1) if m >> x & 1) for m in range(4)]
    cells = [pair for pair in product(sets, repeat=2) if any(pair)]
    root = {"merged": (sets[3],), "split": (sets[1], sets[2])}
    counts = Counter()
    for a, b, c, d in product(cells, repeat=4):
        rows = (a+b, c+d)
        games = {k: winning(rows, 2, 2, frozen)
                 for k, frozen in (("write", ()), ("fixed", (0, 2)))}
        for name, starts in root.items():
            machine, entry = observation(rows, starts)
            match = check_match(rows, starts, machine, entry)
            require(match == (conflict(rows, starts) is None), (rows, starts))
            for mode, frozen in (("write", ()), ("fixed", (0, 2))):
                trace = stable(machine, frozen)
                exact = trace and match
                safe = all(any(start <= block for block in games[mode]) for start in starts)
                brute = policy(rows, starts, frozen)
                require(safe == bool(brute), (mode, rows, starts, safe, brute))
                require(not exact or safe, (rows, starts))
                counts[name, mode, "sources"] += 1
                counts[name, mode, "trace"] += trace
                counts[name, mode, "exact"] += exact
                counts[name, mode, "safe"] += safe
                counts[name, mode, "safe_only"] += safe and not exact
                counts[name, mode, "no_safe_trace"] += trace and not safe
                counts[name, mode, "no_trace_safe"] += safe and not trace
    cols = ("sources", "trace", "exact", "safe", "safe_only", "no_safe_trace", "no_trace_safe")
    yield "entry mode " + " ".join(cols)
    for name in root:
        for mode in ("write", "fixed"):
            yield " ".join([name, mode] + [str(counts[name, mode, f]) for f in cols])


def examples():
    # A query to each office returns no or yes, without changing its owner.
    for n in range(2, 11):
        owners = frozenset(range(n))
        rows = tuple(tuple(frozenset({x}) if (e == x) == o else frozenset()
                           for e in owners for o in (False, True)) for x in owners)
        merged, split = (owners,), tuple(frozenset({x}) for x in owners)
        m, _ = observation(rows, merged)
        s, _ = observation(rows, split)
        no = range(0, 2*n, 2)
        require(len(m) == 2**n-1 and len(s) == n, n)
        require(not stable(m, no) and stable(s, no), n)
        require(conflict(rows, merged) and not conflict(rows, split), n)
    yield "Hidden owner tested for 2 through 10 offices (1023 vs 10 rows at 10)."

    # A read-only acknowledgement moves hidden world 0 to 1.
    # {0} is not a surviving block, yet starting within {0,1} is safe.
    rows = ((frozenset({1}),), (frozenset({1}),))
    w = winning(rows, 1, 1, (0,))
    require(frozenset({0}) not in w and frozenset({0, 1}) in w, w)
    yield "Read-only memory may require a strict superset of the initial fibre."

    # The first response is forced; it leaves both worlds possible.
    # After the response there is no legal common second response.
    rows = (({1, 2}, set()), ({1}, set()), (set(), {2}))
    start = (frozenset({0}),)
    require(conflict(rows, start)[1] == (0,), rows)
    require(not any(start[0] <= b for b in winning(rows, 1, 2, ())), rows)
    yield "Hidden fork after a common output fails at the second request."

    # A revealed initial state can make a change of knowledge observable.
    rows = (({1}, set()), ({0}, {0, 1}))
    merged, _ = observation(rows, (frozenset({0, 1}),))
    split, _ = observation(rows, (frozenset({0}), frozenset({1})))
    require(stable(merged, (0,)) and not stable(split, (0,)), rows)
    yield "Fixed reply 0 preserves the merged future but changes a singleton future."

    # Covering all three singleton entries requires two overlapping states.
    rows = (({0, 1}, set()), ({1}, {1}), (set(), {1, 2}))
    wins = winning(rows, 1, 2, ())
    blocks = list(wins)
    world = frozenset({0, 1, 2})
    def closed(family):
        return (frozenset().union(*family) == world and
                all(any(all(rows[x][a] for x in b) and
                        any(successors(rows, b, a) <= d for d in family)
                        for a in range(2)) for b in family))
    covers = [family for mask in range(1 << len(blocks))
              if closed(family := [b for i, b in enumerate(blocks) if mask >> i & 1])]
    require(min(map(len, covers)) == 2, covers)
    require(all(sum(map(len, family)) > len(world) for family in covers), covers)
    yield "Three-world case admits two overlapping controller states and no partition."


if __name__ == "__main__":
    text = "\n".join([*examples(), *census()]) + "\n"
    if "--check" in sys.argv and Path(__file__).with_suffix(".txt").read_text() != text:
        sys.exit("Nondeterministic census differs from the recorded results.")
    print(text, end="")
