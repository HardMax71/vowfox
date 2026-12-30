"""Finite controls for the proofs. Run from a checkout with the CLI built."""
from collections import Counter
from functools import cache
from itertools import product, combinations
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def clocks():
    trials = 0
    for d, behind, ahead, slack in product(range(5), range(4), range(4), range(8)):
        # Safe and compulsory sets for *any* predicate. No larger observation
        # can be unsafe, and the compulsory tail is monotone.
        unsafe = {x for t in range(d + 1) for x in range(max(t - behind, 0), t + ahead + 1)}
        required = {x for x in unsafe if x + behind >= d + 1 + slack}
        assert (not required) == (behind + ahead <= slack)
        for k in range(13):
            ok = all(x < k for x in unsafe) and k <= max(0, d + 1 + slack - behind)
            assert ok == (d + 1 + ahead <= k <= d + 1 + slack - behind)
            trials += 1
    print("Alarm thresholds checked:", trials)


def memory():
    # Aggregate observations, queries and answers by exact integer weight.
    # Enumerate message assignments independently of the decoding tables.
    def check(counts, n, k):
        def w(o, q, a):
            return counts[4*o + 2*q + a]

        def encoder_score(enc):
            return sum(max(sum(w(o, q, a) for o in range(n) if enc[o] == m)
                           for a in range(2))
                       for m in range(k) for q in range(2))

        def decoder_score(table):
            return sum(max(sum(w(o, q, rule[q]) for q in range(2)) for rule in table)
                       for o in range(n))

        one = max(map(encoder_score, product(range(k), repeat=n)))
        two = max(map(decoder_score, product(product(range(2), repeat=2), repeat=k)))
        assert one == two
        return one

    for counts in product(range(3), repeat=8):
        if any(counts):
            for k in (1, 2):
                check(counts, 2, k)
    independent_bits = [int(o[q] == a) for o in product(range(2), repeat=2)
                        for q in range(2) for a in range(2)]
    wins = [check(independent_bits, 4, k) for k in range(1, 5)]
    assert wins == [4, 6, 7, 8]
    print("Weighted tables checked:", 3**8-1, "at K=1,2. Two-bit successes out of 8:", wins)


def questions():
    # Enumerate decision trees by testing feasibility at successive heights.
    # No cost-to-go or subset-sorted table is shared with the Lean planner.
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", HERE / "Tables.lean"],
        cwd=ROOT, text=True)
    counts = Counter()
    for i, line in enumerate(output.splitlines()):
        num, height, first = map(int, line.split())
        assert i == num
        rows = frozenset(tuple((i >> (4*j+h)) & 1 for j in range(3)) for h in range(4))

        def feasible(s, limit):
            if len(s) == 1:
                return True
            return limit > 0 and any(can_ask(s, limit, j) for j in range(3))

        def can_ask(s, limit, j):
            left = {r for r in s if r[j]}
            return bool(left and s - left and feasible(left, limit-1)
                        and feasible(s - left, limit-1))

        minimum = next(h for h in range(4) if feasible(rows, h))
        assert minimum == height
        choice = next((j for j in range(3) if can_ask(rows, minimum, j)), 3)
        assert choice == first
        counts[height] += 1
    assert sum(counts.values()) == 4096
    print("Binary panels by optimal depth:", dict(sorted(counts.items())))

    cutoffs = (4000, 5000, 6000, 7000)
    fixed = min(len(qs) for k in range(5) for qs in combinations(cutoffs, k)
                if len({tuple(q >= d for q in qs) for d in cutoffs}) == 4)
    assert fixed == 3
    print("Four refund thresholds: fixed questions", fixed, "adaptive", 2)


def joint(n, u):
    # Enumerate all safe Boolean functions directly, including nonmonotone
    # ones. Observation x ranges from 0 through n+2u-1 (both ends included).
    samples = list(product(range(n+u), range(u+1)))
    feasible = []
    for bits in product(range(2), repeat=n+2*u):
        losses = []
        for d in range(n):
            if any(bits[t+b] and t <= d for t, b in samples):
                losses.append(len(samples)+1)
            else:
                losses.append(sum(not bits[t+b] and t > d for t, b in samples))
        feasible.append((len(set(bits)), losses))

    @cache
    def worst(lo, hi, k, height):
        best = min(max(errors[lo:hi]) for used, errors in feasible if used <= k)
        if height:
            for q in range(lo+1, hi):
                best = min(best, max(worst(lo, q, k, height-1), worst(q, hi, k, height-1)))
        return best

    for k in (1, 2):
        for h in range(5):
            expect = ((n+u-1)*(u+1) if k == 1 else
                      (u+1)*((n-1)//(2**h)) + u*(u+1)//2)
            assert worst(0, n, k, h) == expect
    if n == 4 and u == 1:
        print("Misses among", len(samples), "samples at depths 0..2:",
              [[worst(0, n, k, h) for h in range(3)] for k in (1, 2)])


if __name__ == "__main__":
    clocks()
    memory()
    questions()
    for size, uncertainty in product(range(1, 7), range(1, 4)):
        joint(size, uncertainty)
    print("Joint optima checked: 6 sizes x 3 uncertainty bounds x 2 memory budgets x 5 depths")
