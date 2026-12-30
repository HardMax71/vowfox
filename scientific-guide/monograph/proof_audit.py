"""Validate the dependencies reported by the book's #print axioms commands."""
import re

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = "accepted._native.native_decide.ax_1_1"
REPORT = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)


def audit(output, module=None):
    reports = REPORT.findall(output)
    if len(reports) != output.count("depends on axioms:"):
        raise ValueError("Unrecognised Lean axiom report")
    for decl, names in reports:
        allowed = STANDARD
        if module == "FlatGround" and decl == "FlatGround.result":
            allowed = STANDARD | {NATIVE}
        extra = {name.strip() for name in names.split(",")} - allowed
        if extra:
            raise ValueError(f"{decl} uses unexpected axioms {sorted(extra)}")
    if "sorryAx" in output:
        raise ValueError("An admitted proof was reported")
