"""Compare the CLI's two symbolic inputs with an independent finite calculation."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def solutions(unused, difference):
    # Evaluate the two guards directly. Discarding an impossible quote
    # here does not depend on the migration checker or any SMT model.
    return [(quoted, discount) for quoted in range(10001)
            if quoted - unused == difference
            for discount in range(quoted + 1)
            if 10000 - (quoted - discount) == unused and discount != 0]


def review(cli, candidate, data, status):
    p = subprocess.run([cli, "migrate", "--review", "-", "--map", HERE / "map.fox",
                        HERE / "before.fox", candidate, "--json"],
                       input=json.dumps(data) + "\n", capture_output=True, text=True, timeout=180)
    report = json.loads(p.stdout)
    assert p.returncode == {"retained": 1, "inconclusive": 3}[status], report
    assert report["status"] == status and "replacement" not in report
    assert not report["installed"] and not report["search"]["solverFailed"]
    return report


def sweep(cli, folder):
    candidate = folder / "edit.fox"
    text = (HERE / "candidate.fox").read_text()
    results = []
    for u, h in product((2017, 2223, 2801), (6131, 6777, 7003)):
        [(quote, discount)] = solutions(u, h)
        candidate.write_text(text.replace("2223", str(u)).replace("6777", str(h)))
        roster = json.loads((HERE / "roster.json").read_text())
        held = review(cli, candidate, roster, "retained")
        quote_step, wake, price, bill = held["witness"]["steps"]
        assert quote_step["event"] == dict(port="Firm.Quote", fields=dict(units=quote))
        assert wake["event"] == "wake" and wake["afterMs"] == 300001
        assert price["event"] == dict(port="Firm.Discount", fields=dict(units=discount))
        assert bill["beforeReply"]["requests"][0]["fields"]["units"] == quote - discount
        assert bill["afterReply"]["requests"][0]["fields"]["units"] == quote

        # A fixed quote one unit lower cannot trigger this exception.
        at_cut = json.loads((HERE / "boundary.json").read_text())
        for part in ("reviewed", "current"):
            at_cut[part]["rows"][0]["saved"]["fields"]["quoted"] = quote - 1
        pending = review(cli, candidate, at_cut, "inconclusive")
        assert "witness" not in pending
        results.append(dict(unused=u, difference=h, quote=quote, discount=discount,
                            before=quote-discount, after=quote, fixedQuote=quote-1))
    return dict(replayed=len(results), unresolvedControls=len(results), differencesFromOracle=0,
                results=results)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(sweep(sys.argv[1], Path(work)), indent=2))
