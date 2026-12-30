"""Check three write policies and match every shuffled arm to the saved counter."""
from itertools import product
from pathlib import Path
import sys
LAB = Path(__file__).resolve().parents[2] / "expressibility" / "lab"
sys.path.insert(0, str(LAB))
from clockcase import process
from factor import discover, generated_clock, scramble, source
from realize import assess

if not __debug__:
    raise SystemExit("Run without -O so the certificate comparisons are checked.")

def winning_entries(edges, writable):
    blocks = {1, 2, 3}
    while True:
        keep = set()
        for block in blocks:
            for reply in range(2):
                out = [edges[2*s + reply] for s in range(2) if block & (1 << s)]
                targets = blocks if reply in writable else {block}
                if 0 not in out and any(all(z & ~t == 0 for z in out) for t in targets):
                    keep.add(block)
        if keep == blocks:
            return sum(any(entry & ~b == 0 for b in keep) for entry in (1, 2, 3))
        blocks = keep

counts = [sum(winning_entries(e, w) for e in product(range(4), repeat=4))
          for w in (set(), {1}, {0, 1})]
assert counts == [647, 649, 655]

original = discover(assess(process())[1]["Clock"])
shuffled = discover(scramble(generated_clock(20), 20))
assert source(original) == (LAB / "inferred.fox").read_text()
assert source(original) != source(shuffled)
assert len(source(original).encode()) == len(source(shuffled).encode()) == 5131
rename = (0, 6, 4, 1, 3, 2, 5)
assert sorted(rename) == list(range(7))
assert (rename[original.entry[0]], original.entry[1]) == shuffled.entry
assert {rename[q] for q in original.terminals} == shuffled.terminals
assert (original.meter, original.limit) == (shuffled.meter, shuffled.limit)
assert {(rename[q], e) for q, e in original.rules} == set(shuffled.rules)
for (q, e), arms in original.rules.items():
    for a, b in zip(arms, shuffled.rules[rename[q], e], strict=True):
        assert (a.reply, rename[a.dest], a.change) == (b.reply, b.dest, b.change)
print(counts, "All clock arms agree under the tag permutation.")
