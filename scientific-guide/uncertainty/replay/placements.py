"""Differential replay on fixed-seed histories. Run with the Vowfox executable path."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys
import tempfile

sys.path.insert(0, str(Path("runtime/tests").resolve()))
import histories as h

rng = Random(20261231)


def trials(plan, size):
    """Choose one schedule first so the bounds always admit a timeline."""
    initial = rng.choice([h.fresh, h.sample["initial"],
                          dict(h.sample["initial"], ageMs=299998, fields={"attempt": 2})])
    choices = ["Desk.Ask", "Desk.Retry", h.ready, dict(h.ready, fields={"attempt": 2}), "wake"]
    if initial == h.fresh:
        choices = ["Desk.Ask", "Desk.Ask", *choices]
    times = sorted(rng.randrange(5) for _ in range(size))
    if initial == h.fresh and rng.randrange(2):
        times = [t + (300000 if i else 0) for i, t in enumerate(times)]
    data = dict(initial=initial, calls=[], links=[])
    prior, last = initial, 0
    for i, t in enumerate(times):
        event = rng.choice(choices)
        req = h.request(prior, t - last, event)
        prior, = h.run(plan, req)
        last = t
        row = dict(id=str(i), fromMs=max(0, t-rng.randrange(2)), toMs=t+rng.randrange(2), event=event)
        mode = rng.randrange(4)
        if mode == 0:
            row["observed"] = prior
        elif mode == 1:
            row["confirmed"] = dict(requestPorts=[r["port"] for r in prior["requests"]])
        else:
            field = rng.choice(["state", "decision"])
            row["confirmed"] = {field: prior[field]}
        data["calls"].append(row)
        for j in range(i):
            if rng.randrange(4) == 0:
                gap = t - times[j]
                data["links"].append(dict(before=str(j), after=str(i),
                                          minMs=max(0, gap-rng.randrange(2)), maxMs=gap+rng.randrange(2)))
    if rng.randrange(4) == 0:
        row = rng.choice(data["calls"])
        row.pop("observed", None)
        row["confirmed"] = dict(decision=rng.choice(["commit", "reject", "idle"]))
    rng.shuffle(data["calls"])
    return data


def main():
    src = h.examples / "deadline.fox"
    counts, schedules = Counter(), 0
    with tempfile.TemporaryDirectory() as tmp:
        plan = h.pack(src, Path(tmp))
        for size in (2, 3, 4):
            for _ in range(32):
                data = trials(plan, size)
                try:
                    count, possible, universal = h.brute(data, plan)
                    status = "consistent" if universal else "ambiguous" if possible else "inconsistent"
                    result = h.history(src, data, status)
                    assert (result["possible"], result["universal"]) == (possible, universal)
                    h.replayed(data, result, plan)
                except Exception:
                    print(json.dumps(data))
                    raise
                schedules += count
                counts[status] += 1
    print(schedules, "schedules", dict(counts))


if __name__ == "__main__":
    main()
