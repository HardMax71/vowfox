"""Reproduce the fixed encoder in Chapter 10 with Python 3.10+.

This independent search enumerates encoders up to renaming messages,
all release decisions per message, and all feasible interval partitions
of the deadlines. It assumes neither monotone codes nor threshold alarms.
"""

from itertools import combinations, product


def miss_budget(n, u, k, h):
    """The capacity formula, inverted by a scan of integer budgets."""
    leaves = 2**h
    floor = u * (u + 1) // 2
    for budget in range((n + u) * (u + 1) + 1):
        finite = max(0, 1 + (budget - floor) // (u + 1))
        never = max(0, 1 - u + budget // (u + 1))
        capacity = min(leaves, k - 1) * finite
        if leaves >= k:
            capacity += never
        if n <= capacity:
            return budget
    raise AssertionError("Withholding every case must be feasible")


def encoders(length, k, prefix=(0,)):
    """Assign names by order of first appearance to remove label symmetry."""
    if len(prefix) == length:
        yield prefix
    else:
        for message in range(min(k, max(prefix) + 2)):
            yield from encoders(length, k, prefix + (message,))


def interviews(n, h):
    # Every interval partition with at most 2**h leaves can be realised
    # by querying the middle boundary recursively on each side.
    for count in range(1, min(n, 2**h) + 1):
        for cuts in combinations(range(1, n), count - 1):
            yield tuple(zip((0,) + cuts, cuts + (n,)))


def exhaustive(n, u, k, h):
    samples = [(t, t + b) for t in range(n + u) for b in range(u + 1)]
    impossible = len(samples) + 1
    best = impossible
    partitions = tuple(interviews(n, h))
    for code in encoders(n + 2 * u, k):
        decoders = []
        for mask in range(2 ** (max(code) + 1)):
            losses = []
            for deadline in range(n):
                misses = 0
                for age, reading in samples:
                    release = mask & (1 << code[reading])
                    if release and age <= deadline:
                        misses = impossible
                        break
                    if not release and age > deadline:
                        misses += 1
                losses.append(misses)
            decoders.append(losses)
        # One decoder serves every deadline at a leaf. The code is shared.
        costs = {(lo, hi): min(max(d[lo:hi]) for d in decoders)
                 for lo in range(n) for hi in range(lo + 1, n + 1)}
        for leaves in partitions:
            best = min(best, max(costs[leaf] for leaf in leaves))
    return best


if __name__ == "__main__":
    grid = set(product(range(1, 6), range(1, 3), range(1, 4), range(4)))
    display = list(product([4], [1], range(1, 6), range(3)))
    results = {}
    for case in sorted(grid.union(display)):
        found = exhaustive(*case)
        predicted = miss_budget(*case)
        if found != predicted:
            raise AssertionError((case, found, predicted))
        results[case] = found
    print(f"Matched {len(grid)} grid cases and {len(results) - len(grid)} extra table cases")
    print("n=4 u=1")
    print("K  h=0  h=1  h=2")
    for k in range(1, 6):
        print(k, *(f"{results[4, 1, k, h]:4d}" for h in range(3)))
