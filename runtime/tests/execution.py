"""Replay captured native observations, then change only the Fox policy."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
sys.path.insert(0, str(EXAMPLES))
from adapter import Execution, Observation, Operation, Publication, Result, Status, Work, decide


def replay(cli: str, runner: str, source: Path, changed: bool) -> None:
    traces = json.loads((EXAMPLES / "captures.json").read_text())["traces"]
    result = Result("output\n", "", 0)
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        plan = Path(tmp) / "execution.turn"
        plan.write_bytes(subprocess.check_output([cli, "pack", source]))
        with subprocess.Popen([runner, plan], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            assert proc.stdin and proc.stdout
            for key, rows in traces.items():
                execution = Execution(key, Status[rows[0]["before"].upper()])
                for index, row in enumerate(rows):
                    op = Operation(row["op"])
                    observation = Observation(key, op, result if op == Operation.COMPLETED else None)
                    before = execution.status
                    response = decide(proc.stdin, proc.stdout, before, op)
                    sent = execution.apply(before, observation, response)
                    count += 1
                    # A running execution now cancels immediately. Cases that never
                    # request cancellation while running must still match every capture.
                    if changed and key in {"completion_first", "cancel_first", "timeout_first"}:
                        assert execution.status == Status.CANCELLED and execution.result is None
                        if index == 0:
                            assert not response.refusal
                            assert sent == [
                                Publication(key, Work.REQUEST, Status.CANCELLED, None),
                                Publication(key, Work.STORED, Status.CANCELLED, None),
                            ]
                            try:
                                execution.apply(before, observation, response)
                            except ValueError:
                                pass
                            else:
                                raise AssertionError("accepted stale snapshot")
                        else:
                            assert not sent
                            assert response.refusal == (None if op == Operation.REQUEST else "Ignored")
                        continue
                    assert before.lower() == row["before"]
                    assert (response.refusal or "commit") == row["fox"]
                    assert execution.status.lower() == row["state"]
                    assert [p.port for p in sent] == row["requests"]
                    # Compare independently with the original calls, including the write order.
                    expected = [call for call in row["calls"] if call.startswith(("stored ", "Bus."))]
                    writes = ["stored " + execution.status.lower()] if before != execution.status else []
                    assert writes + [p.port for p in sent] == expected
                    for p in sent:
                        assert (p.execution_id, p.status.lower()) == (key, row["state"])
                        assert p.result == (result if row["state"] == "completed" else None)
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
    assert len(traces) == 5 and count == 18
    print(source.name, count, "turns, completion race winner:", "Cancelled" if changed else "Completed")


def main(cli: str, runner: str) -> None:
    baseline = EXAMPLES / "execution.fox"
    replay(cli, runner, baseline, False)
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
        replay(cli, runner, new, True)


if __name__ == "__main__":
    main(*sys.argv[1:])
