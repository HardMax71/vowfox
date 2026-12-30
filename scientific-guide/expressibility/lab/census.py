"""Cross-check against candidate enumeration on tiny complete processes."""
from itertools import product
from realize import (Answer, OK, NO, Event, Conflict, Inconclusive, Table,
                     verify, explore, assess, pair_test, synthesize)

def check(test, why):
    if not test:
        raise AssertionError(why)

def candidates(visible, split):
    # Both worlds are possible entries. A separate state per entry is
    # without loss for this family (see the argument in the article).
    for size in (1, 2):
        if size == 2 and not split:
            continue
        entry = {"0": 0, "1": size - 1}
        for choices in product(range(-1, size), repeat=size*len(visible)):
            answers = iter(choices)
            cells = []
            for s in range(size):
                row = {}
                for e in visible:
                    t = next(answers)
                    row[e] = (NO, s) if t == -1 else (OK, t)
                cells.append(row)
            yield Table(entry, [""] * size, cells)

def census():
    # Two requests per world. Nonempty destination sets, commit or refuse.
    # Optional erased moves 0 -> 1 and 1 -> 0. No request is ever suppressed.
    cell = tuple(product((OK, NO), ((0,), (1,), (0, 1))))
    for decodable, split in product((False, True), repeat=2):
        visible = "AB" if decodable else "A"
        all_tables = list(candidates(visible, split))
        yes = total = 0
        for rules in product(cell, repeat=4):
            for mask in range(4):
                def transitions(x):
                    for k in range(2):
                        o, dests = rules[2*x+k]
                        for y in dests:
                            yield Event("AB"[k], y, (("P", "AB"[k] if decodable else "A", o),))
                    if mask & (1 << x):
                        yield Event("Other", 1-x, ())
                p = explore(("P",), {0:("0",), 1:("1" if split else "0",)}, transitions)
                brute = any(verify(p, "P", t) is None for t in all_tables)
                try:
                    pair_test(p, "P")
                    pair = True
                except Conflict:
                    pair = False
                try:
                    t = synthesize(p, "P")
                    built = verify(p, "P", t) is None
                except ValueError:
                    built = False
                check(pair == built == brute, (rules, mask, pair, built, brute))
                yes += int(pair)
                total += 1
        print(f"Two worlds with {len(visible)} local request(s), {1 + int(split)} "
              f"entry signal(s): {yes} of {total} realizable. All tests agree.")

def controls():
    def fail(model):
        try:
            assess(model)
        except Conflict as c:
            return c
        raise AssertionError("missed conflict")
    def atom(dst, o):
        return Event("Check", dst, (("P", "Check", o),))
    # A refused check changes the world. The second check must succeed.
    x = explore(("P",), {0:("h",)}, lambda n: (atom(1, NO if n == 0 else OK),))
    c = fail(x)
    check(c.request == "Check" and {len(a) for _, a in c.paths} == {1, 2}, c)
    # A private managerial update alters the required status before any query.
    x = explore(("P",), {0:("h",)}, lambda n: (Event("Private", 1, ()),),
                mode=lambda n, p: str(n))
    check(fail(x).request == "mode", "status")
    # Identical entire attempts, competing uncontrolled replies.
    x = explore(("P",), {0:("h",)}, lambda n: (atom(0, OK), atom(0, NO)))
    check(fail(x).request == "Check", "unowned choice")
    # Erasing a forbidden attempt can turn an unsafe table into a vacuous pass.
    full = explore(("P",), {0:("h",)}, lambda n: (atom(n, OK),
                   Event("Forbidden", n, (("P", "Forbidden", NO),))))
    filtered = explore(("P",), {0:("h",)}, lambda n: (atom(n, OK),))
    always = Table({"h":0}, [""], [{"Check":(OK,0), "Forbidden":(OK,0)}])
    witness = verify(full, "P", always)
    check(witness[0].replay(full) == 0 and witness[0] == ["Forbidden"] and
          verify(filtered, "P", always) is None, witness)
    print("Suppressed attempt: erroneous approval passes only on the filtered source.")
    # Held-out candidate reverses the order of work.
    x = explore(("P",), {0:("h",)}, lambda n: (atom(0, Answer(True, ("Book", "Send"))),))
    t = Table({"h":0}, [""], [{"Check":(Answer(True, ("Send", "Book")), 0)}])
    check(verify(x,"P",t) == (["Check"],"Book+Send","Send+Book"), t)
    # Independent helper reports. Each is connected on its own. Together
    # they identify a property the raw view cannot identify.
    possible = (("a","c"), ("ab","d"), ("b","cd"))
    for enabled in ((), (0,), (1,), (0,1)):
        def moves(x):
            w, j = x
            if j < 2:
                for z in possible[w][j]:
                    e = f"Read{j}" + (z if j in enabled else "")
                    yield Event(z, (w,j+1), (("P",e,OK),))
            else:
                yield atom(x, OK if w==0 else NO)
        p = explore(("P",), {(w,0):("h",) for w in range(3)}, moves)
        if len(enabled) < 2:
            fail(p)
        else:
            assess(p)
    # An unbounded counter is outside the finite explorer. No truncation verdict.
    try:
        explore(("P",), {0:("h",)}, lambda n: (atom(n+1,OK),), limit=12)
    except Inconclusive as ex:
        print("Inconclusive control:", ex)
    else:
        raise AssertionError("cutoff interpreted as a complete domain")
    print("Refusal, hidden status, uncontrolled choice, work order and helper controls passed.")

if __name__ == "__main__":
    controls()
    census()
