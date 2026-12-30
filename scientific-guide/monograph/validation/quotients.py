"""Finite audits of the sign-off menus and simultaneous child displays.

The first search starts from concrete sets of signatures, the second from
every pair of local encoders up to renaming messages. Neither uses the
candidate bound to prune the search. No Vowfox CLI or dependencies needed.
"""
from collections import Counter
from itertools import combinations, product
from math import prod


def require(ok, evidence):
    if not ok:
        raise AssertionError(evidence)


def encoders(n):
    """Enumerate all partitions of n values, naming messages in first-use order."""
    def extend(prefix, size):
        if len(prefix) == n:
            yield size, prefix
            return
        for symbol in range(size + 1):
            yield from extend(prefix + (symbol,), max(size, symbol + 1))

    yield from extend((), 0)


def decoder_constraints(left, right):
    """For each local message pair, all its table entries must agree."""
    first = {}
    repeats = []
    for i, symbols in enumerate(product(left, right)):
        if symbols in first:
            repeats.append((i, first[symbols]))
        else:
            first[symbols] = i
    return repeats


def displays(rows, cols, outputs):
    left, right = list(encoders(rows)), list(encoders(cols))
    options = [(i, j, decoder_constraints(a, b))
               for i, (_, a) in enumerate(left) for j, (_, b) in enumerate(right)]
    stats = Counter()
    for table in product(range(outputs), repeat=rows * cols):
        # Direct decoder search. Try filling a map from the pair of
        # messages to an answer, rejecting the first conflicting cell.
        viable = set()
        for u, v, tests in options:
            for i, j in tests:
                if table[i] != table[j]:
                    break
            else:
                viable.add((u, v))
        # Compare with the claim about every possible individual encoder.
        row_values = [table[i:i+cols] for i in range(0, len(table), cols)]
        col_values = [table[j::cols] for j in range(cols)]
        row_ok = [i for i, (n, msgs) in enumerate(left)
                  if len(set(zip(msgs, row_values))) == n]
        col_ok = [i for i, (n, msgs) in enumerate(right)
                  if len(set(zip(msgs, col_values))) == n]
        require(viable == set(product(row_ok, col_ok)), (table, viable))
        # Compare the feasible alphabet sizes for encoders using every symbol.
        feasible = {(left[i][0], right[j][0]) for i, j in viable}
        x, y = len(set(row_values)), len(set(col_values))
        predicted = set(product(range(x, rows + 1), range(y, cols + 1)))
        require(feasible == predicted, (rows, cols, table, feasible, predicted))
        stats[x, y] += 1
    total = sum(stats.values())
    require(total == outputs ** (rows * cols), total)
    print(f"{rows} by {cols}, {outputs} replies. {total} tables, "
          f"{total * len(options)} table/encoder pairs, "
          f"{stats[rows, cols]} tables needing both full displays.")
    return total, total * len(options)


def approval_graph(k, revisions, anonymous):
    """Bit i of a destination set means that concrete state i is possible.

    Live state indices are subsets of named signers. Public approval can
    select any missing signature. An unavailable action has no successors.
    The public terminal allows only the "closed" action.
    """
    full = (1 << k) - 1
    issued = full + 1
    graph = []
    for signed in range(issued):
        add = [1 << (signed | (1 << i)) if not signed & (1 << i) else 0
               for i in range(k)]
        approve = [sum(add)] if anonymous else add
        revise = [1 << (signed & ~mask) for mask in revisions]
        issue = [1 << issued if signed == full else 0]
        graph.append(approve + revise + issue + ([0] if anonymous else []))
    graph.append([0] * len(graph[0]))
    if anonymous:
        graph[issued][-1] = 1 << issued
    return graph


def language_classes(graph):
    """Compare possible finite words from every concrete starting state.

    Determinize the action graph from all singleton sets together. The
    empty set alone rejects a word. Refine the resulting deterministic
    machine by acceptance and the classes of all successor sets.
    """
    subsets = [1 << q for q in range(len(graph))]
    ids = {s: i for i, s in enumerate(subsets)}
    dfa = []
    for states in subsets:  # list grows as reachable subsets are discovered
        row = [0] * len(graph[0])
        while states:
            bit = states & -states
            states ^= bit
            for i, succ in enumerate(graph[bit.bit_length() - 1]):
                row[i] |= succ
        for succ in row:
            if succ not in ids:
                ids[succ] = len(subsets)
                subsets.append(succ)
        dfa.append([ids[succ] for succ in row])
    classes = [int(s == 0) for s in subsets]
    while True:
        ranks, new = {}, []
        for label, row in zip(classes, dfa):
            key = (label, *(classes[t] for t in row))
            new.append(ranks.setdefault(key, len(ranks)))
        if classes == new:
            return classes[:len(graph)]
        classes = new


def check_approvals(k, revisions):
    # The named committing words alone already separate all states. Each
    # unavailable named request is a refusal that preserves the state.
    named = language_classes(approval_graph(k, revisions, False))
    public = language_classes(approval_graph(k, revisions, True))
    require(len(set(named)) == 2**k + 1, (k, revisions, named))
    # Compare the resulting partition itself as well as its cardinality.
    blocks = {}
    for i in range(k):
        profile = tuple(bool(mask & (1 << i)) for mask in revisions)
        blocks[profile] = blocks.get(profile, 0) | (1 << i)
    width = 1 + prod(1 + b.bit_count() for b in blocks.values())
    counts = [tuple((s & b).bit_count() for b in blocks.values())
              for s in range(1 << k)] + [None]
    actual = len(set(public))
    require(len(set(zip(public, counts))) == actual == len(set(counts)) == width,
            (k, revisions, public, counts))
    return actual


def approvals():
    total = 0
    # Revision names are immaterial. Two actions with identical masks
    # produce identical transitions, so use one action per distinct mask.
    for k, limit in ((1, 2), (2, 4), (3, 8), (4, 3), (5, 2)):
        histogram = Counter()
        for size in range(1, limit + 1):
            for revisions in combinations(range(1 << k), size):
                histogram[check_approvals(k, revisions)] += 1
        count = sum(histogram.values())
        total += count
        print(f"{k} signers, 1 to {limit} revision masks. "
              f"{count} families, menu sizes {sorted(histogram)}.")
    print(f"Both partitions agree with the predictions for all {total} families.")


if __name__ == "__main__":
    approvals()
    sizes = [displays(*args) for args in ((3, 3, 2), (3, 3, 3), (3, 4, 2))]
    print(f"All {sum(n for n, _ in sizes)} tables agree on every feasible "
          f"message-size pair across {sum(n for _, n in sizes)} encoder tests.")
    print("The individual row and column tests agree with decoder search "
          "for every pair of encoders up to message renaming.")
