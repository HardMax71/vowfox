"""Exhaust the 6^6 labelled three-state tables with two inputs and two replies.

Queries run on one private copy without reset. The original case label
survives in the search even if two cases reach the same current record.
This script uses the Python standard library only.
"""
from collections import Counter
from itertools import product


STATES = range(3)
REQUESTS = range(2)
CELLS = tuple(product(range(2), STATES))  # (reply, successor)
ENTRY = tuple(STATES)  # element u holds the current record of original case u
ABSENT = -1
IDENTIFY = (1, 2, 4)  # each bit set names one acceptable output record


def check(ok, evidence):
    if not ok:
        raise AssertionError(evidence)


def branches(table, belief, request):
    by_reply = {}
    for u, q in enumerate(belief):
        if q != ABSENT:
            reply, successor = table[2 * q + request]
            by_reply.setdefault(reply, [ABSENT] * 3)[u] = successor
    return tuple(tuple(b) for b in by_reply.values())


def possible_stop(belief, targets):
    """The allowed target sets of every remaining original case must overlap."""
    common = -1
    for u, q in enumerate(belief):
        if q != ABSENT:
            common &= targets[u]
    return bool(common)


def one_copy_depth(table, targets):
    """Construct all reachable partial maps, then iterate the depth recurrence."""
    pending = [ENTRY]
    graph = {}
    while pending:
        b = pending.pop()
        if b in graph:
            continue
        if possible_stop(b, targets):
            graph[b] = ()
            continue
        graph[b] = tuple(branches(table, b, e) for e in REQUESTS)
        pending.extend(c for children in graph[b] for c in children)
    won = {b for b in graph if not graph[b]}
    depth = 0
    while ENTRY not in won:
        new = {b for b, actions in graph.items() if b not in won
               and any(all(c in won for c in children) for children in actions)}
        if not new:
            return None
        won.update(new)
        depth += 1
    return depth


def all_pairs(table):
    """Refine the partition by all fixed request words until it stabilizes."""
    ids = (0, 0, 0)
    while True:
        ranks = {}
        refined = []
        for q in STATES:
            signature = tuple((o, ids[n]) for o, n in table[2 * q:2 * q + 2])
            refined.append(ranks.setdefault(signature, len(ranks)))
        if tuple(refined) == ids:
            return len(ranks) == 3
        ids = tuple(refined)


def profile_class(table):
    profiles = {tuple(table[2 * s + e][0] for e in REQUESTS) for s in STATES}
    if len(profiles) != 2:
        return "all equal" if len(profiles) == 1 else "all distinct"
    a, b = profiles
    return "two profiles, differ twice" if all(x != y for x, y in zip(a, b)) else \
        "two profiles, differ once"


def combinatorial_counts():
    """Count independently of the search. Columns list total, pairwise, one copy.

    Each ordered triple of reply profiles admits 3^6 successor assignments.
    Equal profiles everywhere give no observable distinction, ever.

    For three different profiles either request singles out one record. Each
    request fails to preserve its equal-reply pair in 3 of 9 ordered successor
    assignments. Both must fail to prevent identification. A constant-reply
    input on a three-record set can only permute it or destroy a distinction.

    For two profiles let T be the duplicated pair and z the singleton.
    There are 3 choices of T, 4 choices of its profile, and 2 or 1 choices of
    z's profile according as the profiles differ in one or two coordinates.
    The pair T can first become distinguishable exactly when some input
    sends it across profiles, to one member of T and z. There are 4 such
    ordered pairs out of 9. Of 9^2 two-input assignments to T, 9^2 - 5^2
    therefore suffice for pairwise distinction. The two successors from z
    are free, giving a factor of 9.

    If both inputs split the profiles, the crossing input also identifies
    all three states with a follow-up request. If just one input splits,
    it must cross immediately (4 * 9 assignments), or permute T (2 assignments)
    and let the other input cross (4 assignments). A permutation of all
    three states before the first split cannot avoid this condition.
    """
    distinct = 4 * 3 * 2 * 3**6
    across = 9**2 - 5**2
    return {
        "all equal": (4 * 3**6, 0, 0),
        "all distinct": (distinct, distinct, distinct * (9**2 - 3**2) // 9**2),
        "two profiles, differ once": (24 * 3**6, 24 * 9 * across, 24 * 9 * (4 * 9 + 2 * 4)),
        "two profiles, differ twice": (12 * 3**6, 12 * 9 * across, 12 * 9 * across),
    }


def example():
    # The replies to a and b are (1,0), (0,1), (0,0). Every query enters z.
    table = ((1, 2), (0, 2), (0, 2), (1, 2), (0, 2), (0, 2))
    check(all_pairs(table), "all pairs have one-step separators")
    check(one_copy_depth(table, IDENTIFY) is None, "identification must fail")
    # x requires X. The sets for y and z share Y, so querying a once suffices.
    check(one_copy_depth(table, (1, 2, 2)) == 1, "merge y and z")
    check(one_copy_depth(table, (1, 2, 6)) == 1, "overlap Y with {Y, Z}")
    check(one_copy_depth(table, (1, 3, 5)) == 0, "all cases admit X")
    print("All pairs separate, yet one copy cannot identify the original record.")
    print("Merging y and z, or making Y acceptable to both, requires just one request.")
    print("A common target permits stopping immediately.")


def census():
    totals, pairs, adaptive = Counter(), Counter(), Counter()
    for table in product(CELLS, repeat=6):
        label = profile_class(table)
        separates = all_pairs(table)
        succeeds = one_copy_depth(table, IDENTIFY) is not None
        check(not succeeds or separates, table)
        totals[label] += 1
        pairs[label] += int(separates)
        adaptive[label] += int(succeeds)

    print(f"{'reply profiles':28} {'tables':>7} {'pairwise':>9} {'one copy':>9}")
    for label, expected in combinatorial_counts().items():
        actual = totals[label], pairs[label], adaptive[label]
        check(actual == expected, (label, expected, actual))
        print(f"{label:28} {actual[0]:7} {actual[1]:9} {actual[2]:9}")
    t, p, a = map(sum, (totals.values(), pairs.values(), adaptive.values()))
    print(f"{'total':28} {t:7} {p:9} {a:9}")
    check((t, p, a) == (46656, 35640, 31104), (t, p, a))
    print(f"At least one inseparable pair in {t - p} tables.")
    print(f"Every pair separates but no identifying tree on one copy in {p - a} tables.")
    print(f"An identifying tree on one copy exists in {a} tables.")


if __name__ == "__main__":
    example()
    census()
