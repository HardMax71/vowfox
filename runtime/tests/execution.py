"""Replay captured native observations, then change only the Fox policy."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def replay(cli: str, source: Path, changed: bool) -> None:
    traces = json.loads((EXAMPLES / "captures.json").read_text())["traces"]
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        plan = Path(tmp) / "execution.turn"
        plan.write_bytes(subprocess.check_output([cli, "pack", source]))
        with subprocess.Popen([cli, "run", plan], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for key, rows in traces.items():
                state = rows[0]["before"].capitalize()
                for index, row in enumerate(rows):
                    before = state
                    print(json.dumps({"state": before, "event": row["op"]}), file=proc.stdin, flush=True)
                    reply = json.loads(proc.stdout.readline())
                    count += 1
                    state = reply["state"]
                    work = reply["requests"]
                    ports = [r["port"] for r in work]
                    assert reply["fields"] == {} and reply["stack"] == [] and reply["wakeInMs"] is None
                    assert all(r["fields"] == {} for r in work)
                    if reply["decision"] == "reject":
                        assert state == before and not ports
                        outcome = reply["reason"]
                        assert reply["answers"] == [dict(decision="reject", reason=outcome)]
                    else:
                        outcome = reply["decision"]
                        assert outcome == "commit"
                        assert reply["answers"] == [dict(decision=outcome, state=state, fields={}, requests=work)]
                    if changed and key in {"completion_first", "cancel_first", "timeout_first"}:
                        assert state == "Cancelled"
                        if index == 0:
                            assert outcome == "commit" and ports == ["Bus.RequestCancel", "Bus.ResultStored"]
                        else:
                            assert not ports and outcome == ("commit" if row["op"] == "Api.Cancel" else "Ignored")
                        continue
                    assert before.lower() == row["before"] and state.lower() == row["state"]
                    assert outcome == row["fox"] and ports == row["requests"]
                    expected = [call for call in row["calls"] if call.startswith(("stored ", "Bus."))]
                    writes = ["stored " + state.lower()] if before != state else []
                    assert writes + ports == expected
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
    assert len(traces) == 5 and count == 18
    print(source.name, count, "turns, completion race winner:", "Cancelled" if changed else "Completed")


def main(cli: str) -> None:
    baseline = EXAMPLES / "execution.fox"
    replay(cli, baseline, False)
    # A hypothetical new requirement. Retain the original examples and captures on disk.
    revised = baseline.read_text().split("example CompletionWins")[0].replace(
        "-> Running emit Bus.RequestCancel", "-> Cancelled emit Bus.RequestCancel emit Bus.ResultStored"
    ).replace("must commit Running requests exactly [Bus.RequestCancel]",
              "must commit Cancelled requests exactly [Bus.RequestCancel, Bus.ResultStored]")
    with tempfile.TemporaryDirectory() as tmp:
        new = Path(tmp) / "immediate.fox"
        new.write_text(revised)
        report = subprocess.run([cli, "diff", "--json", baseline, new], capture_output=True)
        assert report.returncode == 1 and json.loads(report.stdout)["sharedRouteDecisions"] == "different"
        replay(cli, new, True)


if __name__ == "__main__":
    main(*sys.argv[1:])
