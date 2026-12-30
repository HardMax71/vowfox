"""Audit one proposed migration of a complete three-case population at a time."""
from collections import Counter, defaultdict, deque
from pathlib import Path
import sys


def parse():
    models = defaultdict(lambda: defaultdict(dict))
    for line in Path(sys.argv[1]).read_text().splitlines():
        label, before, i, event, after, work = line.split()
        action = int(i), event
        rows = models[label][tuple(before.split(","))]
        assert action not in rows
        rows[action] = None if after == "-" else (tuple(after.split(",")), work)
    assert set(models) == {"Original", "Smaller", "Reserved"}
    for label, graph in models.items():
        assert all(len(rows) == 9 for rows in graph.values())
        print(label, len(graph), "populations,", len(graph)*9, "attempts")
    return models


def classify(before, graph):
    """The case index and stage stay fixed. No earlier work is reissued."""
    if before not in graph:
        return "absent", []
    holders = {i for i, stage in enumerate(before) if stage in ("Issued", "Inside")}
    queue = deque([(before, [])])
    seen = {before}
    while queue:
        p, trace = queue.popleft()
        for (i, event), result in graph[p].items():
            step = trace + [f"{i+1}.{event}"]
            if i in holders:
                must = {("Issued", "Holder.Enter"): ("Inside", "Gate.Admit"),
                        ("Inside", "Holder.Leave"): ("Spent", "Gate.Close")}.get((p[i], event))
                if must:
                    target = p[:i] + (must[0],) + p[i+1:]
                    if result != (target, must[1]):
                        return ("immediate" if not trace else "future"), step
            if result is None:
                continue  # no state change or output on blocked attempt
            q, _ = result
            assert q in graph
            assert all(p[j] == q[j] for j in range(3) if j != i)
            if q not in seen:
                queue.append((q, step))
                seen.add(q)
    return "eligible", []


def summary(p):
    return "".join({"fresh":"F","Issued":"I","Inside":"A","Spent":"S"}[s] for s in p)


models = parse()
witnesses = {}
for label, graph in models.items():
    results = {summary(p): classify(p, graph) for p in models["Original"]}
    print(label, "identical whole view", sum(p in graph for p in models["Original"]))
    print(label, dict(Counter(r[0] for r in results.values())))
    print("shortest violating suffix lengths", sorted(Counter(len(w) for _,w in results.values() if w).items()))
    for key in ["III","IIF","IFF","IIS","IIA","IAA"]:
        status, word = results[key]
        print(key, status, " ".join(word))
    witnesses[label] = results
assert all(v[0] == "eligible" for v in witnesses["Original"].values())
assert [len(witnesses["Smaller"][s][1]) for s in ["III","IIF","IFF"]] == [3,4,5]
assert witnesses["Smaller"]["IIS"][0] == "eligible"
assert witnesses["Reserved"]["III"][0] == "absent"
assert witnesses["Reserved"]["IIF"][0] == "eligible"
assert witnesses["Reserved"]["IFF"][0] == "eligible"
for label, results in witnesses.items():
    print(label, "works from every old population?", all(v[0] == "eligible" for v in results.values()))

# Compare every complete old population against independent counts. A
# missing target state fails the test even if it has no protected holders.
for pop in witnesses["Original"]:
    inside, issued, fresh = map(pop.count, "AIF")
    smaller = inside <= 2 and (issued == 0 or inside + issued + fresh <= 2)
    reserved = inside + issued <= 2
    assert (witnesses["Smaller"][pop][0] == "eligible") == smaller
    assert (witnesses["Reserved"][pop][0] == "eligible") == reserved
print("Both counting criteria agree on every old population")
