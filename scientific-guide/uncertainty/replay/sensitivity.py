"""Count possible and forced last-place clearance. Never export identifiers."""
from collections import Counter
from datetime import datetime
import json
import sys

from purchasing import REVERSED, read


def sweep(path):
    radii = [0, 1, 1000, 60_000, 3_600_000, 86_400_000]
    counts = {r: Counter() for r in radii}
    for _, events, extras in read(path):
        if sorted(code for _, code in events) != ["C", "G", "I"] or REVERSED & extras:
            continue
        stamps = {k: datetime.fromisoformat(t) for t, k in events}
        delta = stamps["C"] - max(stamps["G"], stamps["I"])
        ms = delta.days * 86_400_000 + delta.seconds * 1000 + delta.microseconds // 1000
        for r in radii:
            # Closed windows and either order at equality.
            outcome = "every" if ms > 2 * r else "none" if ms < -2 * r else "some"
            counts[r][outcome] += 1
    return counts


if __name__ == "__main__":
    print(json.dumps(sweep(sys.argv[1]), indent=2))
