"""Minimax audit of the unknown-assignment bound for one query per position.

We enumerate each coordinate's equality partition of the possible values,
ignoring the names of its outputs. Permuting coordinates preserves cost.
The solver tries every query directly against all feasible assignments.
It uses neither the claimed bound nor a special pair of witness values.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def partitions(size):
    """Name equivalence classes by order of first appearance."""
    if size == 0:
        yield ()
    else:
        for prefix in partitions(size - 1):
            for value in range(max(prefix, default=-1) + 2):
                yield prefix + (value,)


def decisions(occurrences):
    """Construct the decision tree recurrence for this multiset."""
    worlds = sorted(set(permutations(occurrences)))

    @cache
    def branches(indices):
        splits = []
        for position in range(len(occurrences)):
            buckets = {}
            for i in indices:
                symbol = worlds[i][position]
                buckets.setdefault(symbol, []).append(i)
            # If the answer is already forced, this query adds no evidence.
            if len(buckets) > 1:
                splits.append(tuple(tuple(group) for group in buckets.values()))
        return splits

    def solve(functions):
        answers = [tuple(f[x] for f, x in zip(functions, world)) for world in worlds]

        @cache
        def depth(indices):
            if all(answers[i] == answers[indices[0]] for i in indices):
                return 0
            return 1 + min(max(depth(group) for group in split)
                           for split in branches(indices))

        result = depth(tuple(range(len(worlds))))
        depth.cache_clear()
        return result

    return solve


def audit(occurrences):
    n = len(occurrences)
    domain = range(max(occurrences) + 1)
    solve = decisions(occurrences)
    count = no_common_pair = 0
    for functions in combinations_with_replacement(partitions(len(domain)), n):
        observed = solve(functions)
        sensitive = [f for f in functions if len(set(f)) > 1]
        predicted = min(len(sensitive), n - 1)
        if observed != predicted:
            raise AssertionError((occurrences, functions, observed, predicted))
        if sensitive and not any(all(f[x] != f[y] for f in sensitive)
                                 for x, y in combinations(domain, 2)):
            no_common_pair += 1
        count += 1
    return count, no_common_pair


if __name__ == "__main__":
    total = exceptional = 0
    for n in range(1, 5):
        cases, exceptions = audit(tuple(range(n)))
        total += cases
        exceptional += exceptions
        print(f"n={n}, distinct values. {cases} cases, {exceptions} without a common pair.")
    print(f"All {total} minima agree. {exceptional} have sensitive positions but no common pair.")

    # Additional direct checks with every repeated-value multiplicity
    # pattern up to n=4. Equal occurrences give identical query replies.
    repeated = [(0, 0), (0, 0, 0), (0, 0, 1),
                (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 1, 2)]
    cases = sum(audit(multiset)[0] for multiset in repeated)
    print(f"Repeated values. All {cases} minima agree across {len(repeated)} multisets.")
