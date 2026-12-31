"""Cross-check every two-vertex graph on a small signed credit grid."""
from collections import Counter
from itertools import product


def first_loss(edges, root, cap=None):
    todo = [(root, 0)]
    for length in range(1, 5):
        following = []
        for source, balance in todo:
            for target, delta in edges[source]:
                total = balance + delta
                if total < 0:
                    return length
                following.append((target, total if cap is None else min(cap, total)))
        todo = following
    return 0


def certificate(edges, root):
    # None excludes the other vertex from the successor-closed set.
    for value in (None, 0, 20, 40):
        credit = {root: 0, 1-root: value}
        if all(credit[t] is not None and credit[t] <= credit[s] + w
               for s in edges if credit[s] is not None for t, w in edges[s]):
            return True
    return False


def main():
    counts = Counter()
    for matrix in product((None, -40, -20, 0, 20, 40), repeat=4):
        edges = {s: [(t, matrix[2*s+t]) for t in (0, 1) if matrix[2*s+t] is not None]
                 for s in (0, 1)}
        for root in edges:
            loss = first_loss(edges, root)
            good = certificate(edges, root)
            assert good == (loss == 0), (matrix, root)
            counts["checked"] += 1
            if good:
                counts["safe"] += 1
                if first_loss(edges, root, 32):
                    counts["safe_but_clamp_fails"] += 1
            else:
                counts[f"loss_on_{loss}"] += 1
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
