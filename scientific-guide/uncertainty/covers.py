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


def check_routing():
    """Recover the deployed table from actual packed replies, then close its relation."""
    from pathlib import Path
    from tempfile import TemporaryDirectory
    from frontiers import pack, request, run

    names = ("EastOnly", "WestOnly", "Either")
    states = ("EastTurn", "WestTurn")
    teams = ("East", "West")
    with TemporaryDirectory() as work:
        plan = pack(Path(__file__).parent / "rotation/duty.fox", Path(work))
        opening = run(plan, [request("Panel.Open", eligible=k) for k in names])
        ticks = run(plan, [request("Panel.Rotate", state) for state in states])
        referrals = run(plan, [request("Panel.Refer", state) for state in states])
    for result in opening + ticks + referrals:
        assert result["decision"] == "commit" and not result["fields"] and not result["stack"]
        assert result["wakeInMs"] is None
    assert all(not row["requests"] for row in opening + ticks)
    update = tuple(states.index(r["state"]) for r in ticks)
    answer = []
    for state, reply in zip(states, referrals, strict=True):
        assert reply["state"] == state
        delivery, = reply["requests"]
        assert delivery["port"] == "Desk.Send"
        answer.append(1 << teams.index(delivery["fields"]["toTeam"]))
    initial = tuple(states.index(r["state"]) for r in opening)
    reachable = set(enumerate(initial))
    while True:
        following = {((1, 0, 2)[i], update[m]) for i, m in reachable}
        if following <= reachable:
            break
        reachable |= following
    assert all(answer[m] & (1, 2, 3)[i] for i, m in reachable)
    assert {(2, 0), (2, 1)} <= reachable
    assert len(states) == len(minimum((1, 2, 3), (1, 0, 2)))
    assert not works((update, answer), (1, 2, 3), (1, 2, 0))
    print("Both routing codes cover Either. Four pairs close under rotation.")


if __name__ == "__main__":
    check_routing()
    # Each pair has a common response. All three together do not.
    assert len(minimum((3, 5, 6), (None,) * 3)) == 2
    assert minimum((1, 2, 3), (1, 0, 2)) == (5, 6)
    assert len(minimum((1, 2, 3), (1, 2, 0))) == 3
    for n in (1, 2, 3):
        data = census(n)
        assert sum(data.values()) == (3 * (n + 1)) ** n
        print(n, "(static, online, partition)", dict(sorted(data.items())))
