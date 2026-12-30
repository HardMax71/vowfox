"""Two independent document processes and a parent that issues one due date.
The scheduling attempt reads a snapshot of the two raw child records.
"""
from collections import deque
from itertools import product
from realize import Answer, Event, OK, NO, Conflict, assess, explore

ROOT, IN, AC = "Payment", "Payment/Receipt", "Payment/Acceptance"
ROLES = (ROOT, IN, AC)
DAYS = range(1, 13)

def view(role, date, hide_receipt):
    if role == IN and hide_receipt and date:
        return "present"
    return str(date or "absent")

def join(r, a, hide_receipt):
    return "Schedule(" + view(IN, r, hide_receipt) + "," + view(AC, a, False) + ")"

def process(hide_receipt=False):
    # Source written over dated documents. Delivery order carries no assertion
    # about the order on the documents. The no-document marker is 0.
    def moves(x):
        r, a, done = x
        for day in DAYS:
            recv = "Receive" + str(day)
            accept = "Accept" + str(day)
            yield Event(recv, (r or day, a, done), ((IN, recv, NO if r else OK),))
            yield Event(accept, (r, a or day, done), ((AC, accept, NO if a else OK),))
        reply = NO
        if r and a and not done:
            reply = Answer(True, ("Due" + str(max(30 + r, 30 + a)),))
        yield Event("Schedule", (r, a, done or reply.commit),
                    ((ROOT, join(r, a, hide_receipt), reply),
                     (IN, "Read", OK), (AC, "Read", OK)))
    def mode(x, p):
        r, a, done = x
        return {ROOT: "scheduled" if done else "open", IN: str(r), AC: str(a)}[p]
    return explore(ROLES, {(0, 0, False): ("open", "empty", "empty")}, moves, mode)

def route(action, snapshot, hide_receipt=False):
    # Fixed addresses. Only this wiring routine knows what the parent reads.
    if action.startswith("Receive"):
        return {IN: action}
    if action.startswith("Accept"):
        return {AC: action}
    if action != "Schedule":
        raise ValueError(action)
    # Construct the wire from the candidate's actual child displays, without
    # calling either of the source model's projection/serialization functions.
    receipt = snapshot[IN]
    acceptance = snapshot[AC]
    if receipt == "0":
        receipt = "absent"
    elif hide_receipt:
        receipt = "present"
    if acceptance == "0":
        acceptance = "absent"
    return {ROOT: f"Schedule({receipt},{acceptance})", IN: "Read", AC: "Read"}

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def verify_tree(proc, tables, wiring=route):
    # Independent product run, assembling parent requests from candidate rows,
    # never from the source trace. No updating child before another reads it.
    if proc.roles != ROLES or set(tables) != set(ROLES):
        raise ValueError("wrong subprocess tree")
    queue = deque((x, tuple(tables[p].entry[h] for p, h in zip(ROLES, msg)))
                  for x, msg in proc.start.items())
    seen = set()
    while queue:
        x, states = queue.popleft()
        if (x, states) in seen:
            continue
        seen.add((x, states))
        snapshot = {p: tables[p].mode[s] for p, s in zip(ROLES, states)}
        for p in ROLES:
            require(snapshot[p] == proc.mode(x, p), (x, p))
        for a in proc.edges[x]:
            ports = wiring(a.name, snapshot)
            require(ports == {p: e for p, e, _ in a.ports}, ("wiring", x, a.name))
            new = []
            for p, s in zip(ROLES, states):
                if p in ports:
                    o, s = tables[p].at(s, ports[p])
                    require(o == a.at(p)[1], (x, a.name, p))
                new.append(s)
            queue.append((a.dst, tuple(new)))
    return len(seen)

def diamonds(proc):
    # A stronger obligation than admitting the two linearizations.
    graph = {x: {a.name: a for a in row} for x, row in proc.edges.items()}
    count = 0
    for x, row in graph.items():
        for r, a in product(DAYS, repeat=2):
            u, v = "Receive" + str(r), "Accept" + str(a)
            ab, ba = graph[row[u].dst][v], graph[row[v].dst][u]
            require(ab.dst == ba.dst and row[u].ports == ba.ports and row[v].ports == ab.ports,
                    (x, u, v))
            count += 1
    return count

def checks():
    proc = process()
    _, tables = assess(proc)
    reached = verify_tree(proc, tables)
    sizes = [len(tables[p].cells) for p in ROLES]
    require(len(proc.edges) == 313 and reached >= len(proc.edges), reached)
    print(f"Payment product: {len(proc.edges)} worlds, {reached} product pairs, {sizes} constructed rows, "
          f"{diamonds(proc)} independent squares.")
    # A smaller parent implementable by a direct register expression.
    from realize import Table
    menu = {}
    for r, a in product(range(13), repeat=2):
        if r and a:
            menu[f"Schedule({r},{a})"] = (Answer(True, (f"Due{(a if a > r else r) + 30}",)), 1)
    tiny = Table({"open": 0}, ["open", "scheduled"], [menu, {}])
    candidate = {**tables, ROOT: tiny}
    require(verify_tree(proc, candidate) == reached, "compact join")
    print("Payment alternative: two parent rows, including single issuance.")
    # The date formula is symmetric. Even an implementation with both records
    # exchanged emits the same dates. The declared port identities still matter.
    def swapped(action, snapshot):
        return route(action, {**snapshot, IN:snapshot[AC], AC:snapshot[IN]})
    try:
        verify_tree(proc, candidate, swapped)
    except AssertionError as ex:
        require(ex.args[0][0] == "wiring" and ex.args[0][2] == "Schedule", ex)
        print("Payment wiring: swapped ports detected despite symmetric due dates.")
    else:
        raise AssertionError("exchanged child identities passed")
    try:
        verify_tree(proc, {"Flat": tiny})
    except ValueError as ex:
        require(str(ex) == "wrong subprocess tree", ex)
    else:
        raise AssertionError("flat layout passed")
    try:
        assess(process(True))
    except Conflict as ex:
        require(ex.role == ROOT and ex.request.startswith("Schedule(present,"), ex)
        print(f"Payment missing receipt date: {ex}")
    else:
        raise AssertionError("unobserved date accepted")

if __name__ == "__main__":
    checks()
