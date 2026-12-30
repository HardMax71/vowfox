"""Finite representative checks for an infinite alphabet of opaque keys.

The word carried by the queue uses the actual palette names. Canonical
renaming is used for visited states only. A returned counterexample can be
replayed without interpreting any renaming history.
"""
from argparse import ArgumentParser
from collections import deque
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from realize import Inconclusive


def require(ok, witness):
    if not ok:
        raise AssertionError(witness)


def canonical(pair, literals):
    # A common map on the product preserves cross-component equalities.
    index = {x:i for i, x in enumerate(literals)}
    return tuple(tuple(index.setdefault(x, len(index)) for x in row) for row in pair)


def compare(a, b, count, *, tags=("File",), literals=(), symmetry=False, limit=200000):
    """Pure deterministic machines. State consists solely of occupied slots.
    The caller proves the support bound, equivariance and adequacy of the
    palette. A smaller domain may deliberately be used as a control.
    """
    palette = literals + tuple(range(count))
    require(len(set(palette)) == len(palette), palette)
    todo, seen = deque([(((), ()), ())]), set()
    cells = 0
    while todo:
        pair, word = todo.popleft()
        key = canonical(pair, literals) if symmetry else pair
        if key in seen:
            continue
        if len(seen) == limit:
            raise Inconclusive("key comparison exceeded the reachable product limit")
        seen.add(key)
        names = palette
        if symmetry:
            used = set(literals + pair[0] + pair[1])
            names = tuple(x for x in palette if x in used)
            names += tuple(x for x in palette if x not in used)[:1]
        for tag, x in product(tags, names):
            cells += 1
            reply, left = a(pair[0], tag, x)
            other, right = b(pair[1], tag, x)
            if reply != other:
                return len(seen), cells, (word + ((tag, x),), reply, other)
            todo.append(((left, right), word + ((tag, x),)))
    return len(seen), cells, None


def reference(w):
    # Newest accepted reference first. The outgoing queue item is the oldest.
    def step(state, tag, x):
        if x in state:
            return ("Duplicate",), state
        work = (("Accepted", x),)
        if len(state) == w:
            work += (("Retired", state[-1]),)
        return work, ((x,) + state)[:w]
    return step


def candidate(w, broken=False):
    # Oldest first. Update outgoing work and a separate FIFO imperatively.
    def step(state, tag, x):
        if any(y == x for y in state):
            return ("Duplicate",), state
        next_state = list(state)
        next_state.append(x)
        work = [("Accepted", x)]
        if len(next_state) > w:
            old = next_state.pop(0)
            work.append(("Retired", x if broken else old))
        return tuple(work), tuple(next_state)
    return step


def controls():
    def constant(s, t, x):
        return True, s

    for k in range(7):
        def threshold(s, t, x):
            if x in s:
                return True, s
            return (True, s + (x,)) if len(s) < k else (False, s)
        for symmetry in (False, True):
            require(compare(constant, threshold, k, symmetry=symmetry)[2] is None, k)
            bad = compare(constant, threshold, k+1, symmetry=symmetry)[2]
            require(bad and len(bad[0]) == len(set(bad[0])) == k+1, bad)
    print("Sharpness: each capacity 0 through 6 passes on k names and fails on k+1.")

    # Omitting the shared renaming loses the difference between (A,A) and (A,B).
    same, apart = ((0,), (0,)), ((0,), (1,))
    def independent(pair):
        return tuple(canonical((q,), ()) for q in pair)
    require(independent(same) == independent(apart) and
            canonical(same, ()) != canonical(apart, ()), "cross-component identity")

    def only_literal(s, t, x):
        return x != -1, s
    require(compare(constant, only_literal, 1)[2] is None, "control")
    require(compare(constant, only_literal, 1, literals=(-1,), symmetry=True)[2],
            "omitted literal")

    def order(s, t, x):
        return x >= 0, s
    require(compare(constant, order, 1)[2] is None and not order((), "File", -1)[0],
            "an order guard violates equivariance")

    # A globally new key can be equal to no live key yet fail an all-time check.
    word = (0, 1, 0, 2, 0)
    state, commits = (), set()
    actual, history = [], []
    for x in word:
        reply, state = candidate(2)(state, "File", x)
        actual.append(reply != ("Duplicate",))
        history.append(x not in commits)
        commits.add(x)
    require(actual == [True, True, False, True, True] and history == actual[:-1] + [False],
            (word, actual, history))
    print("Literal, ranking and joint renaming controls passed. A B A C A separates the "
          "two-commit window from all-time duplicate detection.")


def checks():
    # The loose sum of register counts is a sound cutoff even before proving
    # the two representations contain the same keys in reverse order.
    for w in range(1, 6):
        a, b = reference(w), candidate(w)
        full = compare(a, b, 2*w+1)
        reduced = compare(a, b, 2*w+1, symmetry=True)
        require(full[2] is None and reduced[2] is None, (full, reduced))
        require(reduced[0] == w+1 and reduced[1] == (w+1)*(w+2)//2, reduced)
        # Tighten the palette using the proved reversed-order invariant.
        small = compare(a, b, w+1)
        require(small[2] is None, small)
        for symmetry in (False, True):
            bad = compare(a, candidate(w, True), 2*w+1, symmetry=symmetry)[2]
            require(bad and len(bad[0]) == w+1 and bad[1][1][1] == 0
                    and bad[2][1][1] == w, bad)
        print(f"Window {w}: full {full[:2]}, shared support {small[:2]}, "
              f"joint renaming {reduced[:2]} (pairs, cells). Bad payload at {w+1}.")
    controls()
    try:
        compare(reference(2), candidate(2), 5, limit=1)
    except Inconclusive:
        print("Key product with limit 1 is inconclusive.")
    else:
        raise AssertionError("budget was silently ignored")


SOURCE = """module Study.Window
key Account
key Reference
source Desk = File(code: Reference)
sink Audit = Accepted(code: Reference) | Retired(code: Reference)

process Guard by Account {
  state One(latest: Reference) | Two(prior: Reference, latest: Reference)
  start Desk.File(code) -> One(latest = code) emit Audit.Accepted(code)
  in One(latest) {
    on Desk.File(code) {
      when code == latest -> reject Duplicate
      else -> Two(prior = latest, latest = code) emit Audit.Accepted(code)
    }
  }
  in Two(prior, latest) {
    on Desk.File(code) {
      when code == prior or code == latest -> reject Duplicate
      else -> Two(prior = latest, latest = code)
        emit Audit.Accepted(code) emit Audit.Retired(code = prior)
    }
  }
  otherwise reject Unavailable
}

contracts complete
contract First {
  in fresh on Desk.File
  must commit One(latest = event.code) requests exactly [Audit.Accepted(code = event.code)]
}
contract RepeatOne {
  in One on Desk.File when state.latest == event.code must reject Duplicate
}
contract Fill {
  in One on Desk.File when state.latest != event.code
  must commit Two(prior = state.latest, latest = event.code)
    requests exactly [Audit.Accepted(code = event.code)]
}
contract RepeatTwo {
  in Two on Desk.File when state.latest == event.code or state.prior == event.code
  must reject Duplicate
}
contract Replace {
  in Two on Desk.File when state.latest != event.code and state.prior != event.code
  must commit Two(prior = state.latest, latest = event.code)
    requests exactly [Audit.Accepted(code = event.code), Audit.Retired(code = state.prior)]
}
"""


def check_release(cli):
    """Verify all 130 cells over 5 names, the sum-of-slots cutoff. The joint
    product reaches only well-formed states with pairwise distinct keys.
    """
    def record(slots):
        fields = dict(zip(("prior", "latest")[2-len(slots):], slots))
        return ("fresh", "One", "Two")[len(slots)], fields
    names = tuple("ABCDE")
    states = [s for n in range(3) for s in permutations(names, n)]
    cases = list(product(states, names))
    batch = []
    for s, x in cases:
        tag, fields = record(s)
        batch.append(json.dumps(dict(state=tag, fields=fields, ageMs=0,
            event=dict(port="Desk.File", fields=dict(code=x)))))
    with TemporaryDirectory(prefix="window-") as tmp:
        path = Path(tmp) / "window.fox"
        path.write_text(SOURCE, encoding="utf-8")
        def run(*cmd, data=None):
            p = subprocess.run([cli, *cmd], input=data, capture_output=True, text=True)
            require(p.returncode == 0, p.stdout + p.stderr)
            return p.stdout
        require(run("--version").strip() == "Vowfox v0.2.0", "version")
        print(run("check", "--strict", "--verbose", path).replace(str(path),"window.fox").strip())
        lines = run("decide", path, "--batch", "--input", "-",
                    data="\n".join(batch)+"\n").splitlines()
    require(len(lines) == len(cases) == 130, len(lines))
    compiled = {}
    for i, ((s, x), raw) in enumerate(zip(cases, lines), 1):
        a = json.loads(raw)
        require(a["inputLine"] == i and a["status"] == "ok" and a["wakeInMs"] is None
                and not a["stack"] and len(a["answers"]) == 1, a)
        reply, target = reference(2)(s[::-1], "File", x)
        refusal = reply == ("Duplicate",)
        work = [] if refusal else [{"port": "Audit."+name, "fields": {"code": key}}
                                   for name, key in reply]
        require(a["decision"] == ("reject" if refusal else "commit")
                and a.get("reason") == ("Duplicate" if refusal else None)
                and a["requests"] == work and (a["state"], a["fields"]) == record(target[::-1]), a)
        compiled[s, x] = (reply, target[::-1])
    print(f"v0.2.0 window: {len(states)} reachable records and {len(compiled)} decisions "
          "agree with the reference, including key payloads and order.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cli", help="Run the independent v0.2.0 example")
    args = parser.parse_args()
    if args.cli:
        check_release(args.cli)
    else:
        checks()
