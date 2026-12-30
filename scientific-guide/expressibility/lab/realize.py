"""Exact local realizability on finite graphs. Only Python's standard library."""
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Callable, Hashable, Optional

State = Hashable

@dataclass(frozen=True)
class Answer:
    # Each decision includes a commit tag or a refusal reason, and ordered work.
    commit: bool
    work: tuple[str, ...] = ()
    reason: str = ""

    def __post_init__(self):
        if self.commit == bool(self.reason) or (not self.commit and self.work):
            raise ValueError("A rejection needs a reason and cannot issue work.")

    def show(self):
        return ("+".join(self.work) or "ok") if self.commit else "-" + self.reason

OK = Answer(True)
NO = Answer(False, reason="Unavailable")

@dataclass(frozen=True)
class Event:
    name: str
    dst: State
    # (role address, projected request, prescribed reply)
    ports: tuple[tuple[str, str, Answer], ...]

    def at(self, role):
        for owner, request, reply in self.ports:
            if owner == role:
                return request, reply
        return None

@dataclass
class Process:
    roles: tuple[str, ...]
    start: dict[State, tuple[str, ...]]
    edges: dict[State, tuple[Event, ...]]
    mode: Callable[[State, str], str]

    def __post_init__(self):
        if not self.start or not self.roles or len(set(self.roles)) != len(self.roles):
            raise ValueError("Expected distinct roles and inhabited entries.")
        for x, msg in self.start.items():
            if x not in self.edges or len(msg) != len(self.roles):
                raise ValueError("Invalid entry")
        for row in self.edges.values():
            for a in row:
                owners = [p for p, _, _ in a.ports]
                if a.dst not in self.edges or len(set(owners)) != len(owners):
                    raise ValueError("Unknown destination or duplicate participant")
                if not set(owners) <= set(self.roles):
                    raise ValueError("Unknown role")

    def roots(self, role):
        i = self.roles.index(role)
        return [(msg[i], x) for x, msg in self.start.items()]

def explore(roles, start, transitions, mode=lambda x, role: "", limit=4096):
    """Stop without a verdict if the caller's finite exploration bound is exceeded."""
    todo = deque(start)
    edges = {}
    while todo:
        x = todo.popleft()
        if x in edges:
            continue
        if len(edges) >= limit:
            raise Inconclusive(f"source exploration exceeded {limit} worlds")
        row = tuple(transitions(x))
        edges[x] = row
        todo.extend(a.dst for a in row if a.dst not in edges)
    return Process(roles, start, edges, mode)

class Inconclusive(Exception):
    pass

class Trace(list):
    """Printable action names with the original root and full hidden edges retained."""
    def __init__(self, root, steps):
        self.root, self.steps = root, tuple(steps)
        super().__init__(a.name for a in self.steps)

    def replay(self, proc):
        x = self.root
        if x not in proc.start:
            raise ValueError("not an entry")
        for a in self.steps:
            if a not in proc.edges[x]:
                raise ValueError("invalid edge")
            x = a.dst
        return x

def offending_path(parents, pair, tail=()):
    steps = list(tail)
    while parents[pair] is not None:
        pair, a = parents[pair]
        steps.append(a)
    return Trace(pair[0], reversed(steps))

class Conflict(Exception):
    """Two legal histories with a common local memory and incompatible outputs."""
    def __init__(self, role, paths, request, outputs):
        self.role, self.paths = role, paths
        self.request, self.outputs = request, outputs
        super().__init__(f"{role} {paths!r} at {request!r} needs {outputs!r}")

def path_to(parents, root):
    steps = []
    while parents[root] is not None:
        root, event = parents[root]
        steps.append(event)
    return list(reversed(steps))

def partition(proc, role):
    skips, writes, answers = {}, {}, {}
    for x, row in proc.edges.items():
        skips[x], writes[x], answers[x] = [], defaultdict(list), defaultdict(list)
        for a in row:
            port = a.at(role)
            if port:
                event, out = port
                answers[x][event].append((out, a))
                if out.commit:
                    writes[x][event].append(a)
                    continue
            skips[x].append(a)
    return skips, writes, answers

def pair_test(proc, role):
    """Reachability with asynchronous erased steps and matching writes."""
    silent, writes, answers = partition(proc, role)
    parents = {(x, y): None for h, x in proc.roots(role)
               for k, y in proc.roots(role) if h == k}
    queue = deque(parents)

    def visit(a, b):
        dst = (a.dst if a else x, b.dst if b else y)
        if dst not in parents:
            parents[dst] = ((x, y), (a, b))
            queue.append(dst)

    def fail(request, left, right, tail=(None, None)):
        root, moves = (x, y), []
        while parents[root] is not None:
            root, step = parents[root]
            moves.append(step)
        moves = moves[::-1] + [tail]
        traces = tuple((root[j], Trace(root[j], (ab[j] for ab in moves if ab[j]))) for j in (0, 1))
        for _, trace in traces:
            trace.replay(proc)
        raise Conflict(role, traces, request, (left, right))

    while queue:
        x, y = queue.popleft()
        if proc.mode(x, role) != proc.mode(y, role):
            fail("mode", proc.mode(x, role), proc.mode(y, role))
        for e, left in answers[x].items():
            for p, a in left:
                for q, b in answers[y].get(e, ()):
                    if p != q:
                        fail(e, p.show(), q.show(), (a, b))
        for a in silent[x]:
            visit(a, None)
        for b in silent[y]:
            visit(None, b)
        for e, left in writes[x].items():
            for a in left:
                for b in writes[y].get(e, ()):
                    visit(a, b)
    return len(parents)

@dataclass
class Table:
    entry: dict[str, int]
    mode: list[str]
    cells: list[dict[str, tuple[Answer, int]]]

    def at(self, s, e):
        return self.cells[s].get(e, (NO, s))

def synthesize(proc, role, limit=4096):
    """Determinize local commit observations only. Check demands before choosing."""
    silent, _, answers = partition(proc, role)
    keys, pending, cells, modes = {}, deque(), [], []

    def store(xs):
        todo, block = list(xs), set()
        while todo:
            x = todo.pop()
            if x not in block:
                block.add(x)
                todo.extend(a.dst for a in silent[x])
        key = frozenset(block)
        if key not in keys:
            if len(keys) >= limit:
                raise Inconclusive(f"construction exceeded {limit} blocks")
            keys[key] = len(keys)
            pending.append(key)
        return keys[key]

    roots = defaultdict(list)
    for h, x in proc.roots(role):
        roots[h].append(x)
    entry = {h: store(xs) for h, xs in roots.items()}
    while pending:
        b = pending.popleft()
        labels = {proc.mode(x, role) for x in b}
        if len(labels) != 1:
            raise ValueError("ambiguous readout")
        modes.append(labels.pop())
        row = {}
        for e in sorted({e for x in b for e in answers[x]}):
            results = [(o, a.dst) for x in b for o, a in answers[x].get(e, ())]
            replies = {o for o, _ in results}
            if len(replies) != 1:
                raise ValueError("ambiguous reply")
            o = replies.pop()
            row[e] = o, store(y for _, y in results) if o.commit else keys[b]
        cells.append(row)
    return Table(entry, modes, cells)

def verify(proc, role, table):
    """Check a candidate from scratch. No reliance on construction block identities."""
    n = len(table.cells)
    if n != len(table.mode) or any(t < 0 or t >= n for t in table.entry.values()):
        raise ValueError("invalid rows")
    for s, row in enumerate(table.cells):
        for o, t in row.values():
            if not 0 <= t < n or (not o.commit and s != t):
                raise ValueError("invalid cell")
    parents = {(x, table.entry[h]): None for h, x in proc.roots(role)}
    todo = deque(parents)
    while todo:
        x, s = todo.popleft()
        if proc.mode(x, role) != table.mode[s]:
            return (offending_path(parents, (x, s)), proc.mode(x, role), table.mode[s])
        for a in proc.edges[x]:
            port = a.at(role)
            t = s
            if port:
                e, expected = port
                actual, t = table.at(s, e)
                if expected != actual:
                    return (offending_path(parents, (x, s), [a]), expected.show(), actual.show())
            dst = (a.dst, t)
            if dst not in parents:
                parents[dst] = ((x, s), a)
                todo.append(dst)
    return None

def assess(proc, limit=4096):
    """Check all roles for conflicts before attempting the larger construction."""
    counts = {p: pair_test(proc, p) for p in proc.roles}
    tables = {p: synthesize(proc, p, limit) for p in proc.roles}
    for p in proc.roles:
        diff = verify(proc, p, tables[p])
        if diff is not None:
            raise AssertionError((p, diff))
    return counts, tables

def response(proc, pending, mark):
    """For every starting state, require a fair continuation. Then find a fair
    all-pending cycle or return ranks. Graph must be reachable and totalized."""
    if any(not row for row in proc.edges.values()):
        raise Inconclusive("supply the contract's idle steps for quiescent states")

    def reach(start, allowed):
        parents = {start: None}
        todo = deque([start])
        while todo:
            x = todo.popleft()
            for a in proc.edges[x]:
                if allowed(a.dst) and a.dst not in parents:
                    parents[a.dst] = (x, a.name)
                    todo.append(a.dst)
        return parents

    for x in proc.edges:
        if not any(mark(y, a) for y in reach(x, lambda _: True) for a in proc.edges[y]):
            return "vacuous", x
    # Rank counts distinct marked edges accessible within the pending subgraph.
    ranks = {}
    for x in filter(pending, proc.edges):
        paths = reach(x, pending)
        marks = [(y, a) for y in paths for a in proc.edges[y] if pending(a.dst) and mark(y, a)]
        for y, a in marks:
            if a.dst == x:
                return "cycle", (x, path_to(paths, y) + [a.name])
        ranks[x] = len(marks)
    for x in ranks:
        for a in proc.edges[x]:
            if pending(a.dst) and ranks[x] < ranks[a.dst] + int(mark(x, a)):
                raise AssertionError("invalid rank")
    return "rank", ranks
