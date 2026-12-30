"""Test the full migration criterion for three old cases and three targets."""
from itertools import combinations, permutations, product

CASES = range(3)
TARGETS = frozenset("abc")
# Each partition labels observations in order of first appearance.
PARTITIONS = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
OPTIONS = tuple(frozenset(s) for n in range(4) for s in combinations("abc", n))


def has_importer(h, allowed):
    """Test every function from the observed labels to the target values."""
    maps = product("abc", repeat=len(set(h)))
    return any(all(move[h[u]] in allowed[u] for u in CASES) for move in maps)


def criterion(h, allowed):
    """Each class must admit a common choice for all its cases."""
    for observation in set(h):
        common = TARGETS
        for u in CASES:
            if h[u] == observation:
                common = common.intersection(allowed[u])
        if not common:
            return False
    return True


def pairwise(h, allowed):
    # Include self-pairs to reject an empty target set even on a singleton.
    return all(allowed[u] & allowed[v] for u, v in product(CASES, repeat=2)
               if h[u] == h[v])


def main():
    total = possible = 0
    false_positives = set()
    for h in PARTITIONS:
        for allowed in product(OPTIONS, repeat=3):
            total += 1
            exists = has_importer(h, allowed)
            possible += exists
            if exists != criterion(h, allowed):
                raise AssertionError((h, allowed))
            if pairwise(h, allowed) and not exists:
                false_positives.add((h, allowed))

    example = tuple(map(frozenset, ("ab", "bc", "ac")))
    expected = {((0, 0, 0), p) for p in permutations(example)}
    if false_positives != expected or (total, possible) != (2560, 1289):
        raise AssertionError((total, possible, false_positives ^ expected))
    print("Three old cases, three targets, five observation partitions.")
    print(f"Function search and the intersection criterion agreed on all {total} instances.")
    print(f"{possible} instances admitted a total importer.")
    print(f"Pairwise intersection admitted {len(false_positives)} further impossible instances.")
    print("All six permute {a,b}, {b,c}, {a,c} within a single observation class.")


if __name__ == "__main__":
    main()
