"""Check labeled squares on a relation, including the actual payment product."""
from collections import defaultdict, deque
from itertools import product

from payment import ROLES, process, route, verify_tree
from realize import NO, assess


def squares(graph, participants):
    """Every disjoint two-step path must have an exact reverse ordering."""
    checked = 0
    for x, row in graph.items():
        for label, mids in row.items():
            left = participants(label)
            if not left:
                raise ValueError("An occurrence needs a participant")
            for y in mids:
                for other, ends in graph[y].items():
                    if not left.isdisjoint(participants(other)):
                        continue
                    reverse = set()
                    for q in row.get(other, ()):
                        reverse.update(graph[q].get(label, ()))
                    if ends - reverse:
                        return checked, (x, label, other, next(iter(ends - reverse)))
                    checked += len(ends)
    return checked, None


def wired(proc, rules):
    work = deque((x, tuple(rules[p].entry[h] for p, h in zip(ROLES, signal)))
                 for x, signal in proc.start.items())
    graph = {}
    while work:
        pair = x, records = work.popleft()
        if pair in graph:
            continue
        row = graph[pair] = defaultdict(set)
        displays = {p: rules[p].mode[r] for p, r in zip(ROLES, records)}
        for e in proc.edges[x]:
            ports = route(e.name, displays)
            nxt, labels = [], []
            for p, r in zip(ROLES, records):
                if p in ports:
                    output, r = rules[p].at(r, ports[p])
                    labels.append((p, ports[p], output))
                nxt.append(r)
            successor = e.dst, tuple(nxt)
            row[e.name, tuple(labels)].add(successor)
            work.append(successor)
    return graph


def parties(label):
    return {p for p, _, _ in label[1]}


def invoice():
    proc = process()
    _, rules = assess(proc)
    graph = wired(proc, rules)
    assert len(graph) == verify_tree(proc, rules) == 625
    assert squares(graph, parties) == (180000, None)
    # Alter one child's answer after receipt without changing any edge endpoint.
    node = next(x for x in graph if x[0] == (1, 0, False))
    row = graph[node]
    key = next(x for x in row if x[0] == "Accept1")
    ((p, e, old),) = key[1]
    assert old != NO
    row[key[0], ((p, e, NO),)] = row.pop(key)
    _, bad = squares(graph, parties)
    assert bad is not None
    print("Independence: 90,000 product squares in both orders. Changed answer detected with identical endpoints.")


def census():
    # Relations on two states for two labels with distinct singleton domains.
    # Directly group complete words by their two projected lengths.
    words = [w for k in range(7) for w in product(range(2), repeat=k)]
    passes = 0
    for masks in product(range(16), repeat=2):
        graph = {x: {a: {y for y in range(2) if mask & (1 << (2*x+y))}
                     for a, mask in enumerate(masks)} for x in range(2)}
        _, bad = squares(graph, lambda a: {a})
        groups = defaultdict(set)
        for word in words:
            relation = {(0, 0), (1, 1)}
            for a in word:
                relation = {(x, y) for x, z in relation for y in range(2)
                            if masks[a] & (1 << (2*z+y))}
            groups[word.count(0), word.count(1)].add(frozenset(relation))
        ok = all(len(results) == 1 for results in groups.values())
        assert (bad is None) == ok
        passes += ok
    print(f"Independence: {passes}/256 pairs of relations commute. Projected words through length six agree.")


if __name__ == "__main__":
    invoice()
    census()
