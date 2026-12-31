"""Independent checks for the shared lottery in Chapter 10. Standard Python 3.10+."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil


def partitions(n, cap):
    """All partitions into at most cap cells, up to renaming."""
    def extend(prefix, used):
        if len(prefix) == n:
            yield prefix
        else:
            for label in range(min(used+1, cap)):
                yield from extend(prefix+(label,), max(used, label+1))
    yield from extend((), 0)


def all_losses(weights, u, k, leaves):
    """Raw encoders and arbitrary interview partitions, with best safe decoders."""
    n = len(weights)
    answers = set()
    maxima = {tuple(max(y for y in range(n) if cells[y] == cells[d])
                    for d in range(n)) for cells in partitions(n, leaves)}
    for code in partitions(n+2*u, k):
        forbidden = [set(code[:m+u+1]) for m in range(n)]
        losses = [[sum(w for x, w in row if code[x] in blocked)
                   for blocked in forbidden] for row in weights]
        for ms in maxima:
            answers.add(tuple(cost[m] for cost, m in zip(losses, ms)))
    return answers


def table(weights, u):
    """Index by reversed deadline, then by reversed threshold."""
    n = len(weights)
    rows = []
    for i, row in enumerate(reversed(weights), 1):
        cost = [sum(w for x, w in row)]
        for r in range(1, i+1):
            cost.append(sum(w for x, w in row if x < n+u+1-r))
        rows.append((cost[-1], [a-b for a, b in zip(cost, cost[1:])]))
    return rows


def sweep(rows, budget, forced, seeds=None):
    """Least prefixes and an active lower bound per prefix."""
    p = [F(0)]
    active = [None]
    for i, (floor, drops) in enumerate(rows, 1):
        if floor > budget:
            return None, None
        level, start = p[-1], None
        if i == 1 and forced:
            level = F(1)
        numerator = floor-budget
        total = 0
        for r in reversed(range(i)):
            numerator += drops[r] * (1+p[r])
            total += drops[r]
            if total and numerator > level*total:
                level, start = numerator/total, r
        if seeds:
            level = F(ceil(seeds*level), seeds)
        assert p[-1] <= level <= p[-1]+1
        p.append(level)
        active.append(start)
    return p, active


def price(rows, active):
    """Expand an active affine lower bound on P_n by backwards substitution."""
    mass = [F(0)]*len(active)
    mass[-1] = F(1)
    coef = [F(0)]*len(rows)
    for i in reversed(range(1, len(active))):
        start = active[i]
        if start is None:
            mass[i-1] += mass[i]
        else:
            drops = rows[i-1][1]
            coef[i-1] = mass[i] / sum(drops[start:])
            for r in range(start, i):
                mass[r] += drops[r]*coef[i-1]
    return list(reversed(coef))


def solve(rows, q, forced):
    """Raise the lower bound until its least prefixes fit the cut limit."""
    budget = F(max(row[0] for row in rows))
    worst = next(i for i, row in enumerate(reversed(rows)) if row[0] == budget)
    adversary = [F(i == worst) for i in range(len(rows))]
    while True:
        p, active = sweep(rows, budget, forced)
        if p[-1] <= q:
            return budget, p, adversary
        coef = price(rows, active)
        total = sum(coef)
        assert total > 0
        adversary = [a/total for a in coef]
        budget += (p[-1]-q)/total


def schemes(p, u):
    """One uniformly shifted grid, enumerated at all breakpoints."""
    endpoints = sorted({level % 1 for level in p} | {F(1)})
    for lo, hi in zip(endpoints, endpoints[1:]):
        cuts = tuple(len(p)+u-r for r in reversed(range(1, len(p)))
                     if ceil(p[r]-lo) > ceil(p[r-1]-lo))
        yield hi-lo, cuts


def check(n, u, k, h, weighted):
    leaves = 2**h
    q, forced = min(leaves, k-1), leaves < k
    weights = [[(t+b, (3*d+7*t+b) % 9 if weighted else 1)
                for t in range(d+1, n+u) for b in range(u+1)] for d in range(n)]
    rows = table(weights, u)
    budget, prefix, adversary = solve(rows, q, forced)
    raw = all_losses(weights, u, k, leaves)
    assert sum(adversary) == 1 and min(adversary) >= 0
    assert min(sum(a*z for a, z in zip(adversary, loss)) for loss in raw) == budget
    expectation = [F(0)]*n
    lottery = list(schemes(prefix, u))
    assert sum(prob for prob, _ in lottery) == 1
    for prob, cuts in lottery:
        assert len(cuts) < k and len(cuts) + (n+u not in cuts) <= leaves
        thresholds = [next((c for c in cuts if c > d+u), n+2*u) for d in range(n)]
        loss = tuple(sum(w for x, w in row if x < t) for row, t in zip(weights, thresholds))
        assert loss in raw
        expectation = [a + prob*b for a, b in zip(expectation, loss)]
    assert max(expectation) == budget
    if (n, u, k, h, weighted) == (5, 1, 2, 1, False):
        assert budget == F(391, 105)
        print('Optimum', budget, 'lottery', lottery)
        print('Deadline distribution', *adversary)
        for m in range(1, 316):
            p, _ = sweep(rows, budget, forced, m)
            assert (p[-1] <= q) == (m == 315)
    # Remove dominated loss vectors before enumerating equal-weight mixtures.
    front = [x for x in raw if not any(x != y and all(a >= b for a, b in zip(x, y))
                                       for y in raw)]
    for m in range(1, 5):
        best = min(max(map(sum, zip(*group))) for group in combinations_with_replacement(front, m))
        for b in (best-1, best):
            p, _ = sweep(rows, F(b, m), forced, m)
            assert (p is not None and p[-1] <= q) == (b == best)


if __name__ == '__main__':
    count = 0
    for n, u, k, h, weighted in product(range(1, 6), [1, 2], range(1, 5), range(4), [False, True]):
        check(n, u, k, h, weighted)
        count += 1
    print(count, 'unrestricted games agree with exact primal and dual certificates')
