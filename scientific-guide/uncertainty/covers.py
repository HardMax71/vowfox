"""One visible record, a partial tick and one decision. No solver required."""

from collections import Counter
from itertools import combinations, product


def minimum(answers, moves, *, partition=False, static=False):
    """Sets of possible histories per memory value. All masks are nonempty."""
    whole = (1 << len(answers)) - 1
    compatible = {}
    for group in range(1, whole + 1):
        ids = [i for i in range(len(answers)) if group >> i & 1]
        common = answers[ids[0]]
        for i in ids[1:]:
            common &= answers[i]
        if common:
            image = 0
            for i in ids:
                if moves[i] is not None:
                    image |= 1 << moves[i]
            compatible[group] = image
    for size in range(1, len(answers) + 1):
        for cover in combinations(compatible, size):
            seen = 0
            for group in cover:
                if partition and seen & group:
                    break
                seen |= group
            else:
                if seen == whole and (static or all(
                    any(compatible[g] & ~h == 0 for h in cover) for g in cover
                )):
                    return cover
    raise AssertionError("Singletons must work")


def transducers(size):
    """Independent check by trying actual deterministic machines with two outputs."""
    for update in product(range(size), repeat=size):
        for output in product((1, 2), repeat=size):
            yield update, output


def works(machine, answers, moves):
    update, output = machine

    def accepts(i, code):
        seen = set()
        while i is not None and (i, code) not in seen:
            if not (answers[i] & output[code]):
                return False
            seen.add((i, code))
            i, code = moves[i], update[code]
        return True

    return all(any(accepts(i, code) for code in range(len(update))) for i in range(len(moves)))


def census(n):
    machines = [(size, m) for size in range(1, n + 1) for m in transducers(size)]
    counts = Counter()
    for answers in product((1, 2, 3), repeat=n):
        for moves in product([None, *range(n)], repeat=n):
            row = (answers, moves)
            online = len(minimum(*row))
            direct = next(size for size, m in machines if works(m, *row))
            assert online == direct, (row, online, direct)
            counts[len(minimum(*row, static=True)), online,
                   len(minimum(*row, partition=True))] += 1
    return counts


if __name__ == "__main__":
    # Each pair has a common response. All three together do not.
    assert len(minimum((3, 5, 6), (None,) * 3)) == 2
    assert minimum((1, 2, 3), (1, 0, 2)) == (5, 6)
    assert len(minimum((1, 2, 3), (1, 2, 0))) == 3
    for n in (1, 2, 3):
        data = census(n)
        assert sum(data.values()) == (3 * (n + 1)) ** n
        print(n, "(static, online, partition)", dict(sorted(data.items())))
