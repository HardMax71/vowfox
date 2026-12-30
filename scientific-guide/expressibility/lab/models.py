"""Two independent input formalisms. No generated table enters either source."""
from dataclasses import dataclass
from realize import Event, Conflict, OK, NO, Answer, assess, explore, response

def require(test, detail):
    if not test:
        raise AssertionError(detail)

@dataclass(frozen=True)
class Transition:
    name: str
    consumes: str
    produces: str
    work: tuple[str, ...] = ()

def workflow(blind=False):
    # Ordinary unit arcs. Open initiates assessment and review. Before
    # forwarding, an authorized return sends the case back for both checks.
    transitions = (Transition("Open", "s", "ab"),
                   Transition("Assess", "a", "A"),
                   Transition("Review", "b", "B"),
                   Transition("Return", "AB", "ab"),
                   Transition("Forward", "AB", "z", ("File", "Notify")))
    def attempts(marking):
        for t in transitions:
            enabled = set(t.consumes) <= marking
            y = marking
            if enabled:
                rest = marking.difference(t.consumes)
                require(not rest.intersection(t.produces), "unsafe marking")
                y = rest.union(t.produces)
            local = "Check" if blind and t.name in ("Review","Assess") else t.name
            yield Event(t.name, y, (("Desk", local, Answer(True, t.work) if enabled else NO),))
    return explore(("Desk",), {frozenset("s"):("new",)}, attempts)

def responses():
    # Fixed DCR event set. Conditions, responses, exclusions and inclusions.
    events = frozenset(("Add", "Sign", "Withdraw", "Reinstate"))
    conditions = {"Sign":{"Add"}}
    required = {"Add":{"Sign"}}
    remove = {"Withdraw":{"Sign"}}
    insert = {"Reinstate":{"Sign"}}
    def moves(x):
        executed, pending, included = x
        for e in sorted(events):
            enabled = e in included and included.intersection(conditions.get(e, ())) <= executed
            y = x
            if enabled:
                y = (executed.union([e]), pending.difference([e]).union(required.get(e, ())),
                     included.difference(remove.get(e, ())).union(insert.get(e, ())))
            yield Event(e, y, (("Case", e, OK if enabled else NO),))
    def mode(x, _):
        return "pending" if x[1] & x[2] else "settled"
    return explore(("Case",), {(frozenset(),frozenset(),events):("new",)}, moves, mode)

def checks():
    net = workflow()
    _, tables = assess(net)
    require(len(net.edges) == len(tables["Desk"].cells) == 6, "net size")
    # Commuting order in the marking never licenses merging the input names.
    try:
        assess(workflow(blind=True))
    except Conflict as c:
        require(c.request == "Check", c)
        print("Net: six markings, merging the two check names loses repeat eligibility.")
    else:
        raise AssertionError("hidden checks")
    p = responses()
    _, ds = assess(p)
    t = ds["Case"]
    s = t.entry["new"]
    require(t.at(s,"Sign")[0] == NO, "condition")
    for e, mode in zip(("Add","Add","Withdraw","Reinstate","Sign"),
                       ("pending","pending","settled","pending","settled")):
        o, s = t.at(s,e)
        require(o == OK and t.mode[s] == mode, (s,e))
    status, _ = response(p, lambda x: bool(x[1] & x[2]), lambda x, a: True)
    require(status == "cycle", status)
    print(f"DCR: {len(p.edges)} markings, {len(t.cells)} rows, exclusion and reinstatement "
          "preserve pending obligations. Infinite Add can violate response.")

if __name__ == "__main__":
    checks()
