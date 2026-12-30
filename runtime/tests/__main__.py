"""Discover the runtime checks and pass each the path to the executable."""
import argparse
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cli", type=Path)
parser.add_argument("--list", action="store_true", help="show discovered suites")
args = parser.parse_args()
files = sorted(p for p in root.rglob("*.py") if p.is_file() and
               not any(part.startswith((".", "_")) for part in p.relative_to(root).parts))
if not files:
    sys.exit(f"No tests found under {root}")
for path in files:
    print(path.relative_to(root), flush=True)
    if not args.list:
        subprocess.run([sys.executable, path, args.cli], check=True)
