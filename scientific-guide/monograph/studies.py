#!/usr/bin/env python3
"""Replay the handoff, network, data and executable studies in the book."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from proof_audit import audit

GUIDE = Path(__file__).resolve().parents[1]
ROOT = GUIDE / "expressibility"
LAB = ROOT / "lab"
MODULES = ("Observation Realization Composition Adequate Guards Limit Progress Helpers "
           "Rectangles Selection Conversation Distributed Tiling History Time Population Independence")


def show(*items):
    print(*items, flush=True)


def executable(name):
    result = shutil.which(name)
    if not result:
        raise SystemExit(f"Missing executable {name}")
    return os.path.abspath(result)


def python(*args):
    report = subprocess.run([sys.executable, "-B", *args], cwd=LAB, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(report.stdout, end="", flush=True)
    report.check_returncode()
    audit(report.stdout)


def build(directory, modules, runtime=None):
    lean = executable("lean")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.37.1," not in version:
        raise SystemExit("Use Lean 4.37.1 for reproduction.")
    with tempfile.TemporaryDirectory(prefix="adequacy-") as work:
        search = work if runtime is None else work + os.pathsep + str(runtime)
        env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS="3")
        env.pop("LEAN_SRC_PATH", None)
        for name in modules.split():
            if isinstance(directory, dict):
                location = directory[name]
            else:
                location = LAB / "compact" if name == "ClockModel" else directory
            show(f"\nChecking {name}.lean")
            report = subprocess.run(
                [lean, "-s65536", "-DwarningAsError=true", "-R", ".", "-o",
                 str(Path(work) / (name + ".olean")), "./" + name + ".lean"],
                cwd=location, text=True, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            if report.stdout:
                show(report.stdout.strip())
            report.check_returncode()
            audit(report.stdout, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    option = parser.add_mutually_exclusive_group()
    option.add_argument("--cli", help="Path to v0.2.0 from the proofs distribution")
    option.add_argument("--python-only", action="store_true", help="Run without Lean")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Re-enable Python assertions to check the examples.")
    cli = str(Path(executable(args.cli)).resolve()) if args.cli else None
    show("Finite experiments")
    for example in ("models", "clockcase", "payment", "dates", "queries", "census", "selection",
                    "conversation", "distributed", "tiling", "history", "timing", "factor", "population", "independence"):
        python(example + ".py")
    subprocess.run([sys.executable, "-B", "lab/choices.py", "--check"], cwd=GUIDE, check=True)
    if not args.python_only:
        paths = {m: ROOT / "proofs" for m in MODULES.split()}
        paths["Retained"] = Path(__file__).resolve().parent
        build(paths, " ".join(paths))
    if cli:
        if subprocess.check_output([cli, "--version"], text=True).strip() != "Vowfox v0.2.0":
            raise SystemExit("Use the v0.2.0 proofs release.")
        invoice = GUIDE / "lab/invoice"
        subprocess.run([cli, "verify", "--strict", "approval.fox", "Consulting_Invoice.lean"],
                       cwd=invoice, check=True)
        groups = {
            GUIDE / "background": "Tables Complete Residual Realize Boundary Compare Parallel",
            GUIDE / "proofs": "Lower Minimum Budget Adequacy Obstruction Workflow Branch "
                              "Controller Interface Coloring Tradeoff",
            invoice: "Consulting_Invoice Invoice Imported Splice Menu",
        }
        paths = {m: d for d, group in groups.items() for m in group.split()}
        build(paths, " ".join(paths), Path(cli).parent / "runtime/lib/lean")
        show("\nChecking released decisions and source certificates")
        python("-c", """import sys
from clockcase import process
from realize import assess
from emit import compare
p = process()
compare(p, 'Clock', assess(p)[1]['Clock'], 'clock.fox', sys.argv[1])""", cli)
        python("vat/check.py", "--cli", cli)
        python("compact/check.py", "--cli", cli)
        runtime = Path(cli).parent / "runtime/lib/lean"
        build(LAB / "compact", "ClockModel FlatReplay FlatCertificate FlatGround "
              "Study_CompactClock ClockStudy", runtime)
        show("The native ground check rejected changed work and a changed contract.")
        python("factor.py", "--cli", cli)
        subprocess.run([cli, "verify", "--strict", "inferred.fox", "inferred/Study_Inferred.lean"],
                       cwd=LAB, check=True)
        build(LAB / "inferred", "ClockModel Study_Inferred InferredStudy", runtime)
        python("history.py", "--cli", cli)
        python("population.py", "--cli", cli)
        python("timing.py", "--cli", cli)
    if args.python_only:
        show("Skipped Lean modules (--python-only):", MODULES)
    if not cli:
        show("Skipped without --cli: background, controller and invoice proofs,"
             " released decisions, source certificates, VAT, flat, compact,"
             " inferred, history, population and timer release checks.")
        show("The selected subset passed.")
    else:
        show("\nAll requested checks passed.")


if __name__ == "__main__":
    main()
