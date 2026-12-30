"""Reconstruct the monitor from Section 5.1 and solve the finite test problems.

Run with Python 3.10 or later. No Vowfox CLI, Lean, or study modules are used.
The observer may submit any of the six attempts on a private copy without
resetting it. Each successful attempt has exactly one work item. The only
refusal reason is Unavailable, distinct from all work items. Hence a single
name per reply retains every observable distinction in this example.
"""

from collections import defaultdict, deque
from itertools import combinations


EVENTS = ("Day", "Determine", "Info", "InfoReply", "Fee", "FeeReply")
PHASES = "ABIFG"
CHANGES = {
    ("A", "Info"): "I",
    ("A", "Fee"): "F",
    ("B", "Fee"): "G",
    ("I", "InfoReply"): "B",
    ("F", "FeeReply"): "A",
    ("G", "FeeReply"): "B",
}


def require(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def turn(state, event):
    phase, days = state
    if not days:
        return phase, state
    if event == "Day":
        if phase not in ("A", "B"):
            return "Paused", state
        if days == 1:
            return "Exhausted", ("Miss", 0)
        return "Tick", (phase, days - 1)
    if event == "Determine" and phase in ("A", "B"):
        return "Timely", ("Met", 0)
    if (phase, event) in CHANGES:
        return "Accepted", (CHANGES[phase, event], days)
    return "Unavailable", state


def reachable(start, cells):
    seen = {start}
    pending = deque([start])
    while pending:
        s = pending.popleft()
        for event in EVENTS:
            _, successor = cells[s, event]
            if successor not in seen:
                pending.append(successor)
                seen.add(successor)
    return seen


def pair_distances(states, cells):
    """Reverse breadth-first search from pairs separated by a single reply."""
    incoming = defaultdict(set)
    distances = {}
    pending = deque()
    for a, b in combinations(states, 2):
        pair = frozenset((a, b))
        for event in EVENTS:
            u, x = cells[a, event]
            v, y = cells[b, event]
            if u != v:
                if pair not in distances:
                    distances[pair] = 1
                    pending.append(pair)
            elif x != y:
                incoming[frozenset((x, y))].add(pair)
    while pending:
        pair = pending.popleft()
        for previous in incoming[pair]:
            if previous not in distances:
                distances[previous] = distances[pair] + 1
                pending.append(previous)
    return distances


def belief_graph(states, cells):
    """Enumerate all reachable candidate sets under all nonmerging attempts.

    An experiment must identify the original state. Along a transcript
    the surviving original candidates correspond bijectively to the current
    states until two candidates give both the same answer and successor.
    That collision loses the test forever, so such actions are omitted.
    A singleton needs no further requests.
    """
    graph = {}
    pending = deque([states])
    while pending:
        belief = pending.popleft()
        if belief in graph:
            continue
        graph[belief] = {}
        if len(belief) == 1:
            continue
        for event in EVENTS:
            branches = defaultdict(list)
            for state in belief:
                reply, successor = cells[state, event]
                branches[reply].append(successor)
            if any(len(part) != len(set(part)) for part in branches.values()):
                continue
            children = {frozenset(part) for part in branches.values()}
            graph[belief][event] = children
            pending.extend(children)
    return graph


def optimal_depth(states, graph):
    """At round k admit a set if some action wins on every reply by k-1."""
    won = {belief for belief in graph if len(belief) == 1}
    depth = 0
    while states not in won:
        new = {belief for belief, actions in graph.items()
               if belief not in won and any(kids <= won for kids in actions.values())}
        require(new, ("No identifying strategy", len(states)))
        won.update(new)
        depth += 1
    return depth


def fixed_experiment(limit, states, cells):
    word = ("FeeReply", "Info", "InfoReply") + ("Day",) * (limit - 1)
    logs = set()
    left_open = set()
    for start in states:
        s = start
        log = []
        for event in word:
            reply, s = cells[s, event]
            log.append(reply)
        logs.add(tuple(log))
        if s[1] > 0:
            left_open.add(start)
    require(len(logs) == len(states), ("Indistinguishable starts", limit))
    require(left_open == {(p, limit) for p in PHASES}, ("Open cases", limit))
    return len(word)


def check_forced_expiry(limit, cells):
    """Explore every common prefix of adjacent allowances in the same phase.

    A successful identification must eventually distinguish this pair.
    Ignore simultaneous identical successors since they destroy that option.
    Each first difference must expire the smaller allowance.
    """
    pending = deque(((p, r), (p, r + 1)) for p in PHASES for r in range(1, limit))
    seen = set()
    while pending:
        a, b = pending.popleft()
        if (a, b) in seen:
            continue
        seen.add((a, b))
        for event in EVENTS:
            u, x = cells[a, event]
            v, y = cells[b, event]
            if u != v:
                require(x == ("Miss", 0), ("Separated without expiry", a, b, event))
            elif x != y:
                pending.append((x, y))


def evaluate(limit):
    states = frozenset([(p, r) for p in PHASES for r in range(1, limit + 1)]
                       + [("Met", 0), ("Miss", 0)])
    cells = {(s, e): turn(s, e) for s in states for e in EVENTS}
    require(reachable(("A", limit), cells) == states, ("Reachability", limit))
    distances = pair_distances(states, cells)
    n = len(states)
    require(len(distances) == n * (n - 1) // 2, ("Missing pair", limit))
    worst = max(distances.values())
    witness = frozenset((("I", limit - 1), ("I", limit)))
    require(worst == distances[witness] == limit, ("Pair depth", limit))
    graph = belief_graph(states, cells)
    adaptive = optimal_depth(states, graph)
    fixed = fixed_experiment(limit, states, cells)
    require(adaptive == fixed == limit + 2, ("Identification depth", limit, adaptive))
    check_forced_expiry(limit, cells)
    return limit, n, len(graph), worst, adaptive, fixed


if __name__ == "__main__":
    print(" D  states  candidate_sets  pair_depth  adaptive_depth  fixed_length")
    for days in range(2, 33):
        print("%2d  %6d  %14d  %10d  %14d  %12d" % evaluate(days))
    print("All checks passed for D = 2 through 32.")
    print("Each adjacent pair first differs by expiry of the smaller allowance.")
    print("The fixed word leaves open exactly the five full-allowance starts.")
