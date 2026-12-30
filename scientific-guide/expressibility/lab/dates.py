"""When can an unkeyed report determine per-invoice nominal dates?

A closed cohort contains one receipt and one acceptance per invoice. The view
keeps invoice IDs on receipts and drops them on acceptances. Multiplicity and
the common time origin are preserved. No arrival order or matching hints.
"""
from collections import Counter, defaultdict
from itertools import product


def project(receipts, assignments):
    return receipts, tuple(sorted(assignments))


def reference(receipts, assignments):
    return tuple(max(r + 30, a + 30) for r, a in zip(receipts, assignments))


def rewrite(receipts, bag):
    if not receipts or len(receipts) != len(bag):
        raise ValueError("Expected a complete nonempty cohort")
    lo, hi = min(bag), max(bag)
    if lo != hi and min(receipts) < hi:
        return None
    return tuple((r if r >= hi else hi) + 30 for r in receipts)


def witnesses(receipts, bag):
    """Two assignments to the same report; IDs follow receipt positions."""
    if rewrite(receipts, bag) is not None:
        raise ValueError("Report has a unique answer")
    i = receipts.index(min(receipts))
    a = sorted(bag)
    a[0], a[i] = a[i], a[0]
    b = a.copy()
    j = b.index(max(b))
    b[i], b[j] = b[j], b[i]
    return tuple(a), tuple(b)


def repair(receipts, bag, fetch):
    """Fetch authenticated acceptance dates only for potentially affected IDs."""
    answer = rewrite(receipts, bag)
    if answer is not None:
        return answer
    hi = max(bag)
    return tuple((r if r >= hi else max(r, fetch(i))) + 30
                 for i, r in enumerate(receipts))


def checks():
    # Build exact answer sets directly from complete keyed databases.
    days = range(1, 13)
    answers = defaultdict(set)
    for r1, r2, a1, a2 in product(days, repeat=4):
        r, a = (r1, r2), (a1, a2)
        report = project(r, a)
        expected = reference(r, a)
        answers[report].add(expected)
        if repair(*report, a.__getitem__) != expected:
            raise AssertionError((r, a, expected))

    counts = Counter()
    for (r, bag), possible in answers.items():
        outcome = rewrite(r, bag)
        if outcome is None:
            a, b = witnesses(r, bag)
            if (project(r, a) != (r, bag) or project(r, b) != (r, bag)
                    or reference(r, a) == reference(r, b)
                    or {reference(r, a), reference(r, b)} != possible):
                raise AssertionError((r, bag, possible, a, b))
            counts["ambiguous"] += 1
        else:
            if possible != {outcome}:
                raise AssertionError((r, bag, possible, outcome))
            counts["tie" if bag[0] == bag[1] else "dominated"] += 1
    if counts != {"tie": 1728, "dominated": 1716, "ambiguous": 7788}:
        raise AssertionError(counts)
    print(f"Two invoices: {len(days)**4} databases, {len(answers)} unkeyed reports, "
          f"{counts['tie'] + counts['dominated']} determinate "
          f"({counts['tie']} ties, {counts['dominated']} dominated), "
          f"{counts['ambiguous']} ambiguous.")
    for r, bag in [((9, 12), (1, 8)), ((2, 11), (3, 12))]:
        print(f"Receipts {r}, acceptance bag {bag}: "
              f"possible dates {sorted(answers[r, bag])}.")


if __name__ == "__main__":
    checks()
