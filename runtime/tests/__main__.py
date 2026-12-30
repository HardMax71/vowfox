"""Run every runtime suite with its own interpreter and temporary files."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cli", type=Path)
parser.add_argument("--native", type=Path, help="run native suites against this library directory")
parser.add_argument("--list", action="store_true", help="show discovered suites")
args = parser.parse_args()
folder = root / "native" if args.native else root


def collect():
    for path in sorted(folder.rglob("*")):
        parts = path.relative_to(root).parts
        if not path.is_file() or any(p.startswith((".", "_")) for p in parts):
            continue
        if (parts[0] == "native") != bool(args.native):
            continue
        if path.suffix == ".py" or (args.native and path.suffix == ".c"):
            yield path


def run(path):
    if path.suffix == ".py":
        command = [sys.executable, path, args.cli]
        if args.native:
            command.append(args.native)
        subprocess.run(command, check=True)
    else:
        with tempfile.TemporaryDirectory() as d:
            binary = Path(d) / "test"
            subprocess.run(["cc", "-Wall", "-Werror", "-Iruntime/include", path,
                            "-L", args.native, "-lvowfox", f"-Wl,-rpath,{args.native.resolve()}",
                            "-o", binary], check=True)
            subprocess.run([binary], check=True)


files = list(collect())
if not files:
    sys.exit(f"No tests found under {folder}")
for path in files:
    print(path.relative_to(root), flush=True)
    if not args.list:
        run(path)
