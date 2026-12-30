"""Anonymous final child reports and an externally established closing signal.

The only observable parent output in the mathematical model is the route
when sealed. Prefixes include the empty report. Report order is unrestricted.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def require(test, detail):
    if not test:
        raise AssertionError(detail)


@dataclass(frozen=True)
class Parent:
    delta: tuple[tuple[int, ...], ...]
    outputs: tuple

    def __post_init__(self):
        n = len(self.outputs)
        if not n or len(self.delta) != n or any(
                len(row) != len(self.delta[0]) or any(t not in range(n) for t in row)
                for row in self.delta):
            raise ValueError("Malformed parent")

    def read(self, word):
        s = 0
        for a in word:
            s = self.delta[s][a]
        return self.outputs[s]

    def distinguish(self, x, y):
        """Shortest common continuation with different terminal answers."""
        paths = {(x, y): ()}
        queue = deque(paths)
        while queue:
            s, t = queue.popleft()
            if self.outputs[s] != self.outputs[t]:
                return paths[s, t]
            for a, pair in enumerate(zip(self.delta[s], self.delta[t])):
                if pair not in paths:
                    paths[pair] = paths[s, t] + (a,)
                    queue.append(pair)
        return None

    def laws(self):
        """Return the first witness of each failed law modulo future readouts."""
        paths = {0: ()}
        queue = deque(paths)
        swap, copy = None, None
        while queue:
            s = queue.popleft()
            for a, t in enumerate(self.delta[s]):
                if t not in paths:
                    paths[t] = paths[s] + (a,)
                    queue.append(t)
                if copy is None:
                    z = self.distinguish(t, self.delta[t][a])
                    if z is not None:
                        copy = paths[s] + (a,) + z, paths[s] + (a,a) + z
                if swap is None:
                    for b in range(a):
                        z = self.distinguish(self.delta[t][b], self.delta[self.delta[s][b]][a])
                        if z is not None:
                            swap = paths[s] + (a,b) + z, paths[s] + (b,a) + z
                            break
        for witness in swap, copy:
            if witness is not None:
                u, v = witness
                require(set(u) == set(v) and self.read(u) != self.read(v), witness)
        return swap, copy

    def by_support(self):
        """Independent oracle. Close the parent product with a support bit mask."""
        todo = [(0, 0)]
        seen, result = set(), {}
        while todo:
            s, mask = todo.pop()
            if (s, mask) in seen:
                continue
            seen.add((s, mask))
            if result.setdefault(mask, self.outputs[s]) != self.outputs[s]:
                return False
            todo.extend((t, mask | (1 << a)) for a, t in enumerate(self.delta[s]))
        return True


# Labels 0,1,2 correspond to Clear, Condition, Concern. Synthetic triage.
ROUTES = ("Straight", "Wording", "Discuss", "Escalate")
SUPPORT = Parent(((0,1,2), (1,1,2), (2,2,2)), ROUTES[:3])
COUNTING = Parent(((0,1,2), (1,1,2), (2,2,3), (3,3,3)), ROUTES)


def bags(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in bags(n-i, k-1):
                yield (i,) + tail


def with_size():
    """Compute connected components of raw count vectors via shared observations.
    A seal supplies the true number of reports. At most one extra copy is possible.
    """
    for k, bound in ((3, 10), (4, 8)):
        vertices = components = 0
        for n in range(bound+1):
            # Enumerate original bags and all delivered bags, independently of
            # the unit-transfer argument. All permutations are possible.
            rows = set(bags(n, k))
            vertices += len(rows)
            raw = {v: {v} for v in rows}
            delivered = {}
            for v in rows:
                for i, count in enumerate(v):
                    if count:
                        raw[v].add(v[:i] + (count+1,) + v[i+1:])
                for obs in raw[v]:
                    delivered.setdefault(obs, set()).add(v)
            while rows:
                root = next(iter(rows))
                seen, pending = {root}, [root]
                while pending:
                    for obs in raw[pending.pop()]:
                        for peer in delivered[obs]:
                            if peer not in seen:
                                pending.append(peer)
                                seen.add(peer)
                same = {u for u in raw if tuple(map(bool, u)) == tuple(map(bool, root))}
                require(seen == same, (root, seen, same))
                rows.difference_update(seen)
                components += 1
        print(f"Size seal: {vertices} bags over {k} labels through size {bound}, "
              f"{components} components, precisely (size, support).")


def checks():
    with_size()
    # The supervisor requests escalation on a second distinct concern.
    for n in range(9):
        for reports in product(range(3), repeat=n):
            route = ("Discuss" if 2 in reports else "Wording" if 1 in reports else "Straight")
            counted = "Escalate" if reports.count(2) >= 2 else route
            require(SUPPORT.read(reports) == route and COUNTING.read(reports) == counted, reports)
    require(SUPPORT.laws() == (None,None), "support")
    require(COUNTING.laws() == (None,((2,), (2,2))), "counting")
    print("Consultation: 9,841 words matched. One duplicated concern fakes a second consultee.")

    # Immediate readouts can agree while a suffix exposes the second copy.
    after_three = Parent(((1,), (2,), (3,), (3,)), (0,0,0,1))
    require(after_three.laws()[1] == ((0,0), (0,0,0)), "later result")
    # Unequal raw rows can implement the same residual answer.
    four_rows = Parent(((1,2,3), (1,2,3), (2,2,3), (3,3,3)),
                       ("Straight","Straight","Wording","Discuss"))
    require(four_rows.laws() == (None,None), "private representation")
    # An idempotent final-write rule still depends on delivery order.
    last = Parent(((0,1), (0,1)), (0,1))
    require(last.laws()[0] and last.laws()[1] is None, "order")

    for n, k in ((2,3), (3,2)):
        total = symmetric = robust = 0
        for delta in product(product(range(n), repeat=k), repeat=n):
            for outputs in product((False,True), repeat=n):
                p = Parent(delta, outputs)
                swap, copy = p.laws()
                safe = swap is None and copy is None
                require(safe == p.by_support(), p)
                total += 1
                symmetric += swap is None
                robust += safe
        print(f"Population: {n} rows, {k} categories. Of {total} tables, "
              f"{symmetric} are symmetric, {robust} also tolerate copies. Both checks agree.")


SOURCE = """module Study.Consultation
key CaseId
source Inbox = Clear | Condition | Concern | Holding | Seal
sink Route = Straight | Wording | Discuss

process Desk by CaseId {
  state Straight | Wording | Discuss | Closed
  start Inbox.Holding -> reject Unavailable
  start Inbox.Clear -> Straight
  start Inbox.Condition -> Wording
  start Inbox.Concern -> Discuss
  start Inbox.Seal -> Closed emit Route.Straight
  in Straight {
    on Inbox.Clear -> Straight
    on Inbox.Condition -> Wording
    on Inbox.Seal -> Closed emit Route.Straight
  }
  in Wording {
    on Inbox.Clear -> Wording
    on Inbox.Condition -> Wording
    on Inbox.Seal -> Closed emit Route.Wording
  }
  in Discuss {
    on Inbox.Clear -> Discuss
    on Inbox.Condition -> Discuss
    on Inbox.Seal -> Closed emit Route.Discuss
  }
  in Straight | Wording | Discuss { on Inbox.Concern -> Discuss }
  otherwise reject Unavailable
}

contracts complete otherwise reject Unavailable
contract FirstClear { in fresh on Inbox.Clear must commit Straight requests exactly [] }
contract FirstCondition { in fresh on Inbox.Condition must commit Wording requests exactly [] }
contract FirstConcern { in fresh on Inbox.Concern must commit Discuss requests exactly [] }
contract EmptyCase { in fresh on Inbox.Seal must commit Closed requests exactly [Route.Straight] }
contract ClearAfterClear { in Straight on Inbox.Clear must commit Straight requests exactly [] }
contract WordingAfterClear { in Straight on Inbox.Condition must commit Wording requests exactly [] }
contract ClearAfterWording { in Wording on Inbox.Clear must commit Wording requests exactly [] }
contract MoreWording { in Wording on Inbox.Condition must commit Wording requests exactly [] }
contract ClearAfterConcern { in Discuss on Inbox.Clear must commit Discuss requests exactly [] }
contract WordingAfterConcern { in Discuss on Inbox.Condition must commit Discuss requests exactly [] }
contract MoreConcern { in Straight | Wording | Discuss on Inbox.Concern must commit Discuss requests exactly [] }
contract Ready { in Straight on Inbox.Seal must commit Closed requests exactly [Route.Straight] }
contract Terms { in Wording on Inbox.Seal must commit Closed requests exactly [Route.Wording] }
contract Meet { in Discuss on Inbox.Seal must commit Closed requests exactly [Route.Discuss] }
"""


def release(cli):
    def run(*cmd, data=None):
        p = subprocess.run([cli, *cmd], input=data, capture_output=True, text=True)
        require(p.returncode == 0, p.stdout + p.stderr)
        return p.stdout
    require(run("--version").strip() == "Vowfox v0.2.0", "version")
    states = ("fresh", *ROUTES[:3], "Closed")
    inputs = ("Clear", "Condition", "Concern", "Holding", "Seal")
    trials = list(product(states, inputs))
    batch = "".join(json.dumps(dict(state=s, fields={}, ageMs=0,
                        event=dict(port="Inbox."+a, fields={}))) + "\n" for s,a in trials)
    with TemporaryDirectory(prefix="consultation-") as tmp:
        path = Path(tmp) / "consultation.fox"
        path.write_text(SOURCE, encoding="utf-8")
        run("check", "--strict", path)
        lines = run("decide", path, "--batch", "--input", "-", data=batch).splitlines()
    require(len(lines) == len(trials) == 25, len(lines))
    cells = {}
    for i, ((s,e), raw) in enumerate(zip(trials, lines), 1):
        a = json.loads(raw)
        require(a["inputLine"] == i and a["status"] == "ok" and a["wakeInMs"] is None
                and not a["stack"] and len(a["answers"]) == 1, a)
        refused = s == "Closed" or e == "Holding"
        work = []
        if refused:
            t = s
        elif e == "Seal":
            t = "Closed"
            work = [dict(port="Route."+("Straight" if s == "fresh" else s), fields={})]
        else:
            t = ROUTES[max(0, states.index(s)-1, inputs.index(e))]
        require(a["decision"] == ("reject" if refused else "commit")
                and a.get("reason") == ("Unavailable" if refused else None)
                and a["requests"] == work and (a["state"], a["fields"]) == (t, {}), a)
        cells[s,e] = a
    table = Parent(tuple(tuple(states.index(cells[s,e]["state"]) for e in inputs[:3])
                         for s in states[:-1]),
                   tuple(cells[s,"Seal"]["requests"][0]["port"] for s in states[:-1]))
    require(table.laws() == (None,None), "release observation laws")
    print("v0.2.0 consultation: 25 cells agree. Terminal routes tolerate anonymous reorder and retry.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cli", help="Check the finite parent on the v0.2.0 proofs distribution")
    args = parser.parse_args()
    if args.cli:
        release(args.cli)
    else:
        checks()
