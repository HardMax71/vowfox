"""Independently recheck a whole journal proposal with the two approved plans."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile

from checkpoints import call, start, count
from journals import pack, snapshot
from review import population


def check(directory):
    old, new = (directory / f"{n}.fox" for n in ("before", "after"))
    core = Path("docs/examples/printing.fox").read_text().split("history Recount")[0]
    old.write_text(core)
    new.write_text(core.replace("Produce", "Fulfil"))
    a, b = pack(old), pack(new)
    one, two = [snapshot(a, name, [start, count]) for name in ("A", "B")]
    raw = population([one, two])
    raw["current"] = dict(edition=1, rows=[two, one])
    req = directory / "snapshot.json"
    req.write_text(json.dumps(raw))
    result = json.loads(call("migrate", "--json", "--review", req, "--certificate", old, new))
    assert result["status"] == "eligible" and not result["installed"]
    assert result["format"] == "vowfox.journal-review/1"
    assert result["replacement"] == json.loads(call(
        "migrate", "--json", "--review", req, old, new))["replacement"]

    def verify(report, code=1):
        checked = json.loads(call("migrate", "--json", "--verify-review", req, "-", a, b,
                                  rows=[report], code=code))
        if code:
            assert "replacement" not in checked and checked["status"] == "failed"
        else:
            assert checked["status"] == "verified" and not checked["installed"]
            assert checked["replacement"] == result["replacement"]

    verify(result, 0)
    for key in ("before", "after", "snapshot", "replacement", "format", "status"):
        verify(dict(result, **{key: None}))
    for key in ("certified", "installed", "contractsCompared"):
        verify(dict(result, **{key: True}))
    tampered = deepcopy(result)
    tampered["replacement"]["rows"].pop()
    verify(tampered)
    swapped = deepcopy(result)
    swapped["replacement"]["rows"][0]["saved"] = swapped["replacement"]["rows"][1]["saved"]
    verify(swapped)
    # Even altering the certificate and the supplied input together must
    # fail if the independently supplied roster or reviewed rows disagree.
    for broken in ([two], [two, two], [two, dict(one, revision=3)],
                   [two, snapshot(a, "A", [start])]):
        stale = dict(raw, current=dict(edition=1, rows=broken))
        req.write_text(json.dumps(stale))
        verify(dict(result, snapshot=stale))
    req.write_text(json.dumps(raw))
    new.write_text(new.read_text() + "\n")
    pack(new)
    verify(result)
    new.write_text(core.replace("correct by Press", "correct by Desk"))
    pack(new)
    verify(dict(result, after=json.loads(b.read_text())))
    held = json.loads(call("migrate", "--json", "--review", req, "--certificate", old, new, code=1))
    assert held["status"] == "retained" and "replacement" not in held and "snapshot" not in held
    print("Verified a two-owner journal proposal. Changed plans, evidence and stale inputs failed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        check(Path(d))
