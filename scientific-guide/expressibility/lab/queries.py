"""Adaptive requests for evidence in a closed invoice batch.

Each query reveals the acceptance date assigned to a chosen invoice.
Every permutation of the reported bag is initially admissible. A strategy
may stop as soon as every remaining assignment gives the same date vector.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product


def minimax(receipts, assignments):
    """Solve the decision tree directly, without using the proposed bound."""
    outputs = {a: tuple(max(r + 30, day + 30) for r, day in zip(receipts, a))
               for a in assignments}

    @lru_cache(maxsize=None)
    def depth(possible):
        if len({outputs[a] for a in possible}) == 1:
            return 0
        costs = []
        for i in range(len(receipts)):
            answers = {}
            for a in possible:
                answers.setdefault(a[i], []).append(a)
            # A constant answer provides no information and can be skipped.
            if len(answers) > 1:
                costs.append(1 + max(depth(tuple(group)) for group in answers.values()))
        return min(costs)

    result = depth(assignments)
    depth.cache_clear()
    return result


def bound(receipts, bag):
    if min(bag) == max(bag):
        return 0
    relevant = sum(r < max(bag) for r in receipts)
    return min(relevant, len(receipts) - 1)


def checks():
    days = (1, 2, 3)
    counts = Counter()
    for n in range(1, 6):
        reports = 0
        for bag in combinations_with_replacement(days, n):
            assignments = tuple(sorted(set(permutations(bag))))
            for receipts in product(days, repeat=n):
                actual = minimax(receipts, assignments)
                expected = bound(receipts, bag)
                if actual != expected:
                    raise AssertionError((receipts, bag, actual, expected))
                counts[actual] += 1
                reports += 1
        expected_reports = 3**n * ((n + 1) * (n + 2) // 2)
        if reports != expected_reports:
            raise AssertionError((n, reports, expected_reports))
    print(f"Adaptive invoice queries: exact minimax agrees on {sum(counts.values())} "
          f"reports for 1 to 5 invoices and dates 1 to 3. "
          f"Reports by worst-case query count: {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    checks()
