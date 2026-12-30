"""Ordinary determination clock from research/cases.md, section 2.

The calendar supplies each eligible day end. A reasoned request to toll
is a different observation from an instruction to set the deadline.
The monitor closes on a timely determination or an exhausted allowance.
"""
from itertools import groupby

if __package__:
    from .realize import Answer, Conflict, Event, NO, Process, assess, explore, pair_test, response, verify
else:
    from realize import Answer, Conflict, Event, NO, Process, assess, explore, pair_test, response, verify


REQUESTS = ("Info", "Fee", "InfoReply", "FeeReply", "Determine", "Day")
INITIAL = ("A", 20)
TOLLS = {
    "Info": {"A": "I"},
    "Fee": {"A": "F", "B": "G"},
    "InfoReply": {"I": "B"},
    "FeeReply": {"F": "A", "G": "B"},
}


def _step(x, request):
    phase, left = x
    if left == 0:
        return phase, x
    if request == "Day":
        if phase not in ("A", "B"):
            return "Paused", x
        if left == 1:
            return "Exhausted", ("Miss", 0)
        return "Tick", (phase, left - 1)
    if request == "Determine" and phase in ("A", "B"):
        return "Timely", ("Met", 0)
    target = TOLLS.get(request, {}).get(phase)
    if target is None:
        return None, x
    return "Accepted", (target, left)


def _moves(x):
    for request in REQUESTS:
        work, dst = _step(x, request)
        out = NO if work is None else Answer(True, (work,))
        yield Event(request, dst, (("Clock", request, out),))


def process() -> Process:
    return explore(("Clock",), {INITIAL: ("Initial",)}, _moves)


def _require(test, witness):
    if not test:
        raise AssertionError(witness)


def _distinguish(table):
    """Partition by complete one-step replies and then by successor class."""
    colors = [0] * len(table.cells)
    depth = 0
    while True:
        index, new = {}, []
        for row in table.cells:
            key = tuple((row[e][0], colors[row[e][1]]) for e in REQUESTS)
            new.append(index.setdefault(key, len(index)))
        if new == colors:
            return len(index), depth
        colors = new
        depth += 1


def _counterexamples(proc, table):
    # Keep the synthesized table intact. Find rows by their access words.
    initial = table.entry["Initial"]
    def follow(s, *requests):
        for request in requests:
            _, s = table.at(s, request)
        return s

    def mutant(reset):
        copy = type(table)(table.entry.copy(), table.mode[:], [row.copy() for row in table.cells])
        active = initial
        for _ in range(20):
            waiting = follow(active, "Info")
            answer, _ = table.at(waiting, "InfoReply")
            # One error resets the countdown to 20, preserving the used flag.
            # The other preserves the allowance but forgets which toll was used.
            dst = follow(initial, "Info", "InfoReply") if reset else active
            copy.cells[waiting]["InfoReply"] = answer, dst
            active = follow(active, "Day")
        return verify(proc, "Clock", copy)

    reset = mutant(True)
    lost = mutant(False)
    _require(reset and len(reset[0]) == 22 and reset[1:] == ("Exhausted", "Tick"), reset)
    _require(lost == (["Info", "InfoReply", "Info"], NO.show(), "Accepted"), lost)
    for name, (trace, expected, actual) in [("reset", reset), ("forgot toll", lost)]:
        prefix = []
        for e, group in groupby(trace):
            n = len(list(group))
            prefix.append(e if n == 1 else f"{e}^{n}")
        print(f"Clock {name}: {' '.join(prefix)} requires {expected}, got {actual}")

    # Stronger than a bad implementation: no decoder can resume both histories
    # from one message containing only the remaining allowance.
    resumed = explore(("Clock",), {("A", 20): ("Initial",), ("B", 20): ("Initial",)}, _moves)
    try:
        pair_test(resumed, "Clock")
    except Conflict as err:
        _require(err.request == "Info" and set(err.outputs) == {"Accepted", NO.show()}, err)
        print("Clock handoff: 20 days alone loses Info eligibility")
    else:
        raise AssertionError("indistinguishable entries should conflict")


def _conditional_progress(proc):
    """Test assumptions only. Limit fee tolls to two, and require an
    answer before the second eligible Day of each pause. All refused
    attempts and arbitrary idle steps remain possible. GF Day rules out
    stuttering forever where the next Day needs a reply first.
    """
    def moves(q):
        x, fees_left, waited = q
        yield Event("Idle", q, ())
        for a in proc.edges[x]:
            opens_fee = a.name == "Fee" and x[0] in ("A", "B")
            if opens_fee and not fees_left:
                continue
            paused_day = a.name == "Day" and x[0] in ("I", "F", "G")
            if paused_day and waited:
                continue
            still_waiting = a.dst[0] in ("I", "F", "G")
            dst = (a.dst, fees_left - int(opens_fee), still_waiting and (waited or paused_day))
            yield Event(a.name, dst, a.ports)

    start = (INITIAL, 2, False)
    graph = explore(proc.roles, {start: ("Initial",)}, moves)
    outcome, ranks = response(graph, lambda q: q[0][1] > 0, lambda q, a: a.name == "Day")
    # A rank result requires a fair extension from every reachable state.
    _require(outcome == "rank", (outcome, ranks))
    _require(set(ranks) == {q for q in graph.edges if q[0][1] > 0}, "missing rank")

    def allowance(q):
        (phase, left), fees_left, waited = q
        unused_info = phase in ("A", "F")
        pause_day_left = phase in ("I", "F", "G") and not waited
        return left + fees_left + int(unused_info) + int(pause_day_left)

    # Independent bound. Every pending state has positive allowance.
    # Opening a pause transfers one unused opportunity to the current pause.
    for q in ranks:
        _require(allowance(q) > 0, q)
        for a in graph.edges[q]:
            if a.dst in ranks:
                cost = int(a.name == "Day")
                _require(ranks[q] >= ranks[a.dst] + cost, (q, a))
                _require(allowance(q) >= allowance(a.dst) + cost, (q, a))
    # One information pause and two fee pauses each consume one eligible
    # day. With no determination, the 23rd observation attains the bound.
    q = start
    latest = ["Info", "Day", "InfoReply"] + 2 * ["Fee", "Day", "FeeReply"] + 20 * ["Day"]
    for name in latest:
        _require(q in ranks, q)
        q = next(a.dst for a in graph.edges[q] if a.name == name)
    _require(q[0] == ("Miss", 0) and latest.count("Day") == allowance(start), q)
    print(f"Clock bounded pauses and GF Day: {len(graph.edges)} extendible states, "
          f"{len(ranks)} ranked pending states, Met or Miss by Day {allowance(start)}")


def _progress(proc):
    def pending(x):
        return x[1] > 0

    # A requester may remain silent even with infinitely many calendar ticks.
    outcome, witness = response(proc, pending, lambda x, a: a.name == "Day")
    _require(outcome == "cycle", witness)
    x, cycle = witness
    _require(x[0] in ("I", "F", "G") and cycle == ["Day"], witness)
    print(f"Clock calendar fairness: pending cycle {x} Day")

    # Even answering each question after one calendar observation permits
    # an infinite run with no counted day. Check a full period from entry.
    x = INITIAL
    for name, work in [("Fee", "Accepted"), ("Day", "Paused"), ("FeeReply", "Accepted")]:
        edge = next(a for a in proc.edges[x] if a.name == name)
        _require(edge.at("Clock")[1] == Answer(True, (work,)) and pending(edge.dst), edge)
        x = edge.dst
    _require(x == INITIAL, x)
    print("Clock GF Day and every pause answered: repeating Fee Day FeeReply stays pending")
    _conditional_progress(proc)

    # Circular diagnostic only. At most 20 counted days can occur before
    # a verdict. Terminal states absorb every attempt, hence this recurrence
    # is equivalent to eventual termination on the original monitor.
    def counts(x, a):
        return not pending(x) or (x[0] in ("A", "B") and a.name == "Day")
    outcome, ranks = response(proc, pending, counts)
    _require(outcome == "rank" and len(ranks) == 100, (outcome, ranks))
    for x, rank in ranks.items():
        for a in proc.edges[x]:
            if pending(a.dst):
                _require(rank >= ranks[a.dst] + int(counts(x, a)), (x, a))
    print(f"Clock circular diagnostic only: GF(counted Day or terminal), {len(ranks)} ranks")

    # An exhausted or answered case cannot generate another accepted reply.
    outcome, x = response(proc, pending, lambda s, a: s[0] == "I" and a.name == "InfoReply")
    _require(outcome == "vacuous" and x[0] in ("B", "G", "Met", "Miss"), (outcome, x))
    print(f"Clock recurring information replies: invalid fairness at {x}")


def checks():
    proc = process()
    counts, tables = assess(proc)
    table = tables["Clock"]
    _require(len(proc.edges) == len(table.cells) == counts["Clock"] == 102, counts)
    _require(verify(proc, "Clock", table) is None, "equivalence failed")
    size, depth = _distinguish(table)
    _require((size, depth) == (102, 20), (size, depth))
    print(f"Clock exact: {size} reachable states, {size * len(REQUESTS)} cells, "
          f"{size * (size - 1) // 2} pairs distinguished within {depth} requests")
    _counterexamples(proc, table)
    _progress(proc)


if __name__ == "__main__":
    checks()
