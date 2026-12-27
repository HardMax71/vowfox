# /// script
# requires-python = ">=3.10"
# dependencies = ["mypy==1.17.1", "pyright==1.1.414", "ruff==0.17.8"]
# ///
"""Python checks for tests/codegen/check.sh."""

import json
import subprocess
import sys
from pathlib import Path


def run(*args, cwd):
    subprocess.run(args, cwd=cwd, check=True)


def check_python(folder):
    files = sorted(folder.glob("*.py"))
    (folder / "pyrightconfig.json").write_text(
        '{"typeCheckingMode":"strict","pythonVersion":"3.10"}')
    run(sys.executable, "-Werror", "-m", "unittest", "discover", cwd=folder)
    run("mypy", "--strict", "--warn-unreachable", "--disallow-any-expr",
        "--python-version", "3.10", *files, cwd=folder)
    run("pyright", "--warnings", "--project", folder, *files, cwd=folder)
    run("ruff", "check", "--isolated", "--target-version", "py310",
        "--extend-select", "ANN,B,I,RUF,SIM,UP", *files, cwd=folder)


def check_bad_calls(folder):
    # A wider signature (e.g. object or Any) would let broken clients compile.
    bad = folder / "bad_calls.py"
    bad.write_text("""import App_Shop_Returns as shop
shop.DeskOpen("4999", 5000)
shop.post(shop.Store(), "id", 0, 0, shop.Pending(4999, 5000))
""")
    result = subprocess.run(["mypy", "--strict", bad], cwd=folder, text=True, stdout=subprocess.PIPE)
    if result.returncode != 1 or result.stdout.count("[arg-type]") != 2:
        raise RuntimeError(f"mypy should reject both calls: {result.stdout}")
    result = subprocess.run(["pyright", "--warnings", "--outputjson", "--project", folder, bad],
                            cwd=folder, text=True, stdout=subprocess.PIPE)
    errors = json.loads(result.stdout)["generalDiagnostics"]
    if result.returncode != 1 or [d.get("rule") for d in errors] != ["reportArgumentType"] * 2:
        raise RuntimeError(f"pyright should reject both calls: {errors}")
    bad.unlink()


if __name__ == "__main__":
    for directory in sys.argv[1:]:
        check_python(Path(directory))
    check_bad_calls(Path(sys.argv[1]))
