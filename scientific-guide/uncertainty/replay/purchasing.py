"""Aggregate BPI Challenge 2019 by item without exporting any case identifiers.

Python 3.11+. Input is the original gzipped XES from the conference site.
"""
from collections import Counter
import gzip
import hashlib
from itertools import permutations
import json
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

ACTIVITIES = {"Record Goods Receipt": "G", "Record Invoice Receipt": "I", "Clear Invoice": "C"}
REVERSED = {"Cancel Goods Receipt", "Cancel Invoice Receipt"}
DIGEST = "43edc7abe7b53c75f53f91b6720ba20878de8a3216b5202ae22a0442b92e9c9a"


def read(src):
    with open(src, 'rb') as raw:
        if hashlib.file_digest(raw, "sha256").hexdigest() != DIGEST:
            raise ValueError("This analysis expects the original compressed XES release")
    with gzip.open(src, "rb") as stream:
        context = ET.iterparse(stream, events=('start', 'end'))
        _, root = next(context)
        for end, trace in context:
            if end != "end" or trace.tag != "trace":
                continue
            events = []
            extras = set()
            count = 0
            for event in trace.iter("event"):
                count += 1
                fields = {c.get("key"): c.get("value") for c in event}
                act = fields["concept:name"]
                if act in ACTIVITIES:
                    ts = fields["time:timestamp"]
                    if len(ts) != 24 or not ts.endswith("Z"):
                        raise ValueError("Mixed timestamp format")
                    events.append((ts, ACTIVITIES[act]))
                else:
                    extras.add(act)
            yield count, events, extras
            trace.clear()
            root.clear()


def project(src):
    counts, ties, omitted, sensitivity = Counter(), Counter(), Counter(), Counter()
    total = items = 0
    for n, events, extras in read(src):
        total += n
        items += 1
        if sorted(x for _, x in events) != ["C", "G", "I"]:
            omitted["not exactly one G, I and C"] += 1
            continue
        if REVERSED & extras:
            omitted["receipt cancellation"] += 1
            continue
        times = sorted(t for t, _ in events)
        if len(set(times)) < 3:
            orders = sorted("".join(x for _, x in p) for p in permutations(events)
                            if [t for t, _ in p] == times)
            ties[" or ".join(orders)] += 1
            continue
        word = "".join(x for _, x in sorted(events))
        counts[word] += 1
        if not any(w in act.lower() for act in extras for w in ("cancel", "delete", "reverse")):
            sensitivity[word] += 1
    assert items == sum(counts.values()) + sum(ties.values()) + sum(omitted.values())
    return dict(items=items, events=total, ordered=counts, tied=ties,
                omitted=omitted, stricter=sensitivity)


if __name__ == "__main__":
    result = project(sys.argv[1])
    if len(sys.argv) > 2:
        fixture = [json.loads(line) for line in Path(sys.argv[2]).read_text().splitlines()]
        expected = Counter()
        for row in fixture:
            order = "".join(ACTIVITIES[e['name']] for e in sorted(row['events'], key=lambda e: e['atMs']))
            expected[order] += row["weight"]
        if expected != result["ordered"]:
            raise ValueError("Published fixture differs from the event projection")
    print(json.dumps(result, indent=2, sort_keys=True))
