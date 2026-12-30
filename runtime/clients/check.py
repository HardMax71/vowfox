"""Exercise three application callers against the same local decision worker."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile


HERE = Path(__file__).resolve().parent
CLI = HERE.parents[1] / ".lake/build/bin/vowfox"
SOURCE = HERE.parents[1] / "docs/examples/deadline.fox"


def clients(root, offline):
    target = root / "target"
    sp.run(["cargo", "build", "--release", "--locked", "--manifest-path", HERE.parent / "Cargo.toml",
            "--target-dir", target, *offline], check=True)
    lib = target / "release"
    native = lib / ("libvowfox.dylib" if sys.platform == "darwin" else "libvowfox.so")
    rust = root / "client"
    sp.run(["rustc", "--edition=2024", "-C", "panic=abort", HERE / "client.rs",
            "--extern", f"vowfox={lib}/libvowfox.rlib", "-L", f"dependency={lib}/deps", "-o", rust],
           check=True)
    scala = shutil.copy(HERE / "Client.scala", root)
    cp = sp.check_output(["scala-cli", "--power", "compile", "--server=false", "--jvm", "system",
                          "--print-class-path", *offline, scala], text=True).strip()
    return {"Python": [sys.executable, HERE / "client.py", native],
            "Rust": [rust], "Scala": ["java", "-cp", cp, "client"]}


def sample(bundle):
    waiting = dict(state="Waiting", fields=dict(attempt=1), event="Desk.Retry")
    rows = [dict(state="fresh", event="Desk.Ask"),
            dict(waiting, ageMs=300000),
            dict(waiting, ageRangeMs=dict(min=300000, max=300001)),
            dict(waiting, ageMs=300001),
            dict(state="fresh", event="é")]
    data = b"".join(json.dumps(row, ensure_ascii=False).encode() + b"\n" for row in rows)
    # Invalid requests make run exit 1 after the last reply.
    result = sp.run([CLI, "run", bundle], input=data, stdout=sp.PIPE)
    assert result.returncode == 1
    opened, retry, uncertain, late, invalid = map(json.loads, result.stdout.splitlines())
    assert "é" in invalid["error"]
    assert opened["decision"] == "commit" and opened["wakeInMs"] == 300001
    assert retry["fields"] == {"attempt": 2} and retry["wakeInMs"] == 1
    assert set(uncertain) == {"error"} and uncertain["error"].startswith("inconclusive:")
    assert late["state"] == "Queued" and late["reason"] == "Closed"
    assert [a["decision"] for a in late["answers"]] == ["commit", "reject"]
    assert late["requests"] == [dict(port="AI.Cancel", fields=dict(attempt=1)),
                                dict(port="People.Assign", fields={})]
    return data, result.stdout


def check(root, offline):
    bundle = root / "support deadline.turn"
    bundle.write_bytes(sp.check_output([CLI, "pack", SOURCE]))
    proof = root / "proofs" / "Support_Deadline.lean"
    sp.run([CLI, "prove", "--strict", "--out", proof.parent, SOURCE], check=True)
    data, expected = sample(bundle)
    # This still parses as the same JSON value, but its bytes were never approved.
    changed = root / "changed.turn"
    changed.write_bytes(bundle.read_bytes() + b" ")
    for name, command in clients(root, offline).items():
        for certificates in ([], [proof]):
            replies = sp.check_output([*command, CLI, bundle, *certificates], input=data, timeout=120,
                                      env={**os.environ, "PYTHONIOENCODING": "ascii"})
            assert replies == expected, name
        refused = sp.run([*command, CLI, changed, proof], input=data, capture_output=True, timeout=120)
        assert refused.returncode != 0 and not refused.stdout, name
        print(name, "matched all five replies in both modes and refused the modified bundle.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached compiler dependencies")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(Path(work), ["--offline"] if args.offline else [])
