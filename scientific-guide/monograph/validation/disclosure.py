"""An initial message, one private copy, no resets and unrestricted finite tests.

Costs count originally live starts ending in Miss. Independent of beliefs.py,
the CLI and Lean. The only commit work is one symbol and refusals are uniform.
Run with Python 3.10+ and the standard library.
"""

from functools import cache
from itertools import product


PHASES = "ABIFG"
EVENTS = ("FeeReply", "Info", "InfoReply", "Fee", "Determine", "Day")
TERMINALS = (("Met", 0), ("Miss", 0))
# Column order follows PHASES. A dash means Unavailable.
PAUSES = {"FeeReply": "---AB", "Info": "I----", "InfoReply": "--B--", "Fee": "FG---"}


def turn(state, request):
    p, r = state
    if r == 0:
        return p, state
    if request == "Day":
        if p in "IFG":
            return "Paused", state
        if r == 1:
            return "Exhausted", ("Miss", 0)
        return "Tick", (p, r - 1)
    if request == "Determine":
        if p in "AB":
            return "Timely", ("Met", 0)
    else:
        phase = PAUSES[request][PHASES.index(p)]
        if phase != "-":
            return "Accepted", (phase, r)
    return "Unavailable", state


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def options(mask, actions):
    """Enumerate all usable first requests and the resulting live subproblems."""
    for action in actions:
        # Distinct predecessors must remain distinct within any one reply class.
        # Otherwise no future deterministic request can tell them apart.
        branches = {}
        expired = 0
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            reply, successor = action[bit.bit_length() - 1]
            group = branches.get(reply, 0)
            if group & successor:
                break
            branches[reply] = group | successor
            expired += reply == "Exhausted"
        else:
            # Timely and Exhausted can only lead to a terminal singleton.
            # All singletons can stop without incurring any further expiry.
            yield expired, [group for group in branches.values() if group.bit_count() > 1]


def optimum_by_subset(states):
    """Start with no probes, increase depth until the costs stop improving."""
    bits = {s: 1 << i for i, s in enumerate((*states, *TERMINALS))}
    actions = []
    for e in EVENTS:
        row = [turn(state, e) for state in states]
        actions.append([(o, bits[t]) for o, t in row])
    masks = range(1 << len(states))
    choices = [tuple(options(mask, actions)) for mask in masks]
    infinity = len(states) + 1
    costs = [0 if mask.bit_count() <= 1 else infinity for mask in masks]
    while True:
        improved = costs.copy()
        for mask, attempts in enumerate(choices):
            if not improved[mask]:
                continue
            for expired, children in attempts:
                candidate = expired
                for child in children:
                    candidate += costs[child]
                if candidate < improved[mask]:
                    improved[mask] = candidate
        if improved == costs:
            require(max(costs) < infinity, "some subsets cannot be identified")
            return costs
        costs = improved


def message_search(states):
    """Choose arbitrary message classes, with a different tree for each class."""
    costs = optimum_by_subset(states)

    @cache
    def best(mask, budget):
        if mask.bit_count() <= budget:
            return 0
        result = costs[mask]
        if budget > 1 and result:
            # The first block must contain the least candidate. Visit every
            # such block, short-circuiting only when no improvement is possible.
            part = mask
            first = mask & -mask
            while part:
                if part & first and costs[part] < result:
                    result = min(result, costs[part] + best(mask ^ part, budget - 1))
                    if result == 0:
                        break
                part = (part - 1) & mask
        return result

    # Adding either terminal to an initial message class changes no minimum.
    # Its first reply identifies it. A singleton live class that would stop
    # immediately may use FeeReply safely to distinguish those terminals.
    return [best(len(costs) - 1, m) for m in range(1, len(states) + 4)]


@cache
def probe(start, largest):
    word = ("FeeReply", "Info", "InfoReply") + ("Day",) * max(0, largest - 1)
    current, log = start, []
    for e in word:
        symbol, current = turn(current, e)
        log.append(symbol)
    return current, tuple(log)


def grouped_probe(states, days, budget):
    """Use consecutive intervals, then count up to the largest value minus one."""
    count = min(days, budget)
    blocks = [[] for _ in range(count)]
    for p, r in states:
        blocks[(r - 1) * count // days].append((p, r))
    blocks[0].extend(TERMINALS)
    # When extra values are available, use as many as there are starts by
    # splitting full-precision groups rather than reusing a single message.
    for block in blocks[:count]:
        while len(blocks) < budget and len(block) > 1:
            blocks.append([block.pop()])
    require(len(blocks) == min(budget, len(states) + 2), "wrong alphabet size")
    logs = set()
    expired = 0
    for message, block in enumerate(blocks):
        largest = max(r for _, r in block)
        for start in block:
            current, log = probe(start, largest)
            logs.add((message, log))
            if start[1] > 0:
                expired += current == ("Miss", 0)
                require((current[1] > 0) == (start[1] == largest), (start, current))
    require(len(logs) == len(states) + 2, (days, budget, "ambiguous message and log"))
    return expired


def main():
    total = 0
    for days in range(2, 33):
        states = list(product(PHASES, range(1, days + 1)))
        exact = message_search(states) if days <= 3 else None
        for budget in range(1, len(states) + 4):
            observed = grouped_probe(states, days, budget)
            total += 1
            if exact is not None:
                require(observed == exact[budget - 1], (days, budget, observed, exact))
            require(observed == 5 * max(days - budget, 0), (days, budget, observed))
        if exact is not None:
            print(f"D={days}: {1 << len(states)} live subsets, exact adaptive optima "
                  f"for M=1..{days+1} are {exact[:days+1]}. All larger budgets spare every start.")
    print(f"Grouped probes passed {total} (D,M) settings for D=2..32 and M=1..5D+3.")
    print("Both terminal starts were identified. Costs count originally live starts ending in Miss.")


if __name__ == "__main__":
    main()
