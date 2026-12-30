"""Repeat all secondary experiments and compare each with its recorded output."""
import argparse
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def replay(name, *args):
    source = HERE / (name + ".py")
    expected = source.with_suffix(".txt").read_text()
    actual = subprocess.check_output([sys.executable, "-B", source, *args], text=True, cwd=HERE.parent)
    if actual != expected:
        delta = unified_diff(expected.splitlines(True), actual.splitlines(True),
                             fromfile=name + ".txt", tofile="new run")
        raise SystemExit("".join(delta))
    print(name + " passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    cli = parser.parse_args().cli.resolve()
    for name in ("invoice", "records", "timing", "loans"):
        replay(name, "--cli", cli)
    for name in ("beliefs", "migration", "disclosure", "active", "quotients", "assignment", "policies"):
        replay(name)
