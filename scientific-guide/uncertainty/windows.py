"""Compare interval projection with all integral placements for two completed calls."""
from collections import Counter
from itertools import permutations, product


def windows(high):
    return [(lo, hi) for hi in range(high + 1) for lo in range(hi + 1)]


def placements(period):
    return range(period[0], period[1] + 1)


def join(previous, gap, window):
    lo = max(previous[0] + gap[0], window[0])
    hi = min(previous[1] + gap[1], window[1])
    return (lo, hi) if lo <= hi else None


def feasible(order, dates, gaps):
    reach = (0, 0)
    for i in order:
        reach = join(reach, gaps[i], dates[i])
        if reach is None:
            return False
    return True


def brute(order, dates, gaps):
    def works(times):
        prev = 0
        for i in order:
            if times[i] - prev not in placements(gaps[i]):
                return False
            prev = times[i]
        return True

    return any(works(ts) for ts in product(*map(placements, dates)))


def local(order, dates, gaps):
    # Incorrect shortcut. Forget the evidence about the predecessor.
    prev = (0, 0)
    for i in order:
        if join(prev, gaps[i], dates[i]) is None:
            return False
        prev = dates[i]
    return True


if __name__ == "__main__":
    counts = Counter()
    for a, b, x, y in product(windows(3), repeat=4):
        args = (a, b), (x, y)
        exact = [brute(p, *args) for p in permutations(range(2))]
        assert exact == [feasible(p, *args) for p in permutations(range(2))]
        guessed = [local(p, *args) for p in permutations(range(2))]
        assert all(not e or g for e, g in zip(exact, guessed))
        counts[sum(exact), sum(guessed)] += 1
    print("Feasible orders (joint, local)", dict(sorted(counts.items())))
    bad = ((0, 1), ((0, 1), (2, 2)), ((0, 0), (1, 1)))
    assert local(*bad) and not feasible(*bad)
    # A single shared offset cancels in the difference. Independent bounds
    # permit false gaps even when the marginal intervals are exact.
    assert {10 + b - a for a, b in product((0, 1), repeat=2)} == {9, 10, 11}
    assert {10 + a - a for a in (0, 1)} == {10}
