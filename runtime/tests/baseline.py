"""An edit to both the rule and its promise must reopen review."""
import json
from pathlib import Path
import shutil
import tempfile

from checkpoints import call

examples = Path("docs/examples")
study = Path("scientific-guide/uncertainty/settlement")


def compare(old, new, detail=None):
    call("check", "--strict", new)
    answer = json.loads(call("check", "--json", "--against", old, new, code=int(detail is not None)))
    assert answer["strict"] and not answer["certified"]
    assert answer["obligationsUnchanged"] is (detail is None)
    if detail:
        assert answer["status"] == "changed" and detail in answer["reason"], answer
    else:
        assert answer["status"] == "ok"


def main(tmp):
    old = study / "approved.fox"
    compare(old, study / "removed.fox", "ConflictingConfirmation")
    new = tmp / "updated.fox"
    new.write_text("// Same requirements\n" + old.read_text().replace(
        "on Provider.Settled -> Here", "on Provider.Settled { -> Here }"))
    compare(old, new)
    new.write_text(old.read_text().replace("NoteUnexpectedCharge emit Ops.SignalReview",
                                          "SignalReview emit Ops.NoteUnexpectedCharge")
                   .replace("NoteUnexpectedCharge, Ops.SignalReview", "SignalReview, Ops.NoteUnexpectedCharge"))
    compare(old, new, "ConflictingConfirmation")
    # Moving the threshold in both the rule and the contracts still passes strict checking.
    limit = examples / "limit.fox"
    new.write_text(limit.read_text().replace(" 5000", " 5001"))
    compare(limit, new, "Small")
    # The entry point can stay identical while an imported type changes.
    for name in ("before", "after"):
        root = tmp / name
        root.mkdir()
        (root / "limit.fox").write_text(limit.read_text().replace(
            "key Claim\ntype Cents = Int[1..50000]", "import Common.Types { Cents }\nkey Claim"))
        (root / "types.fox").write_text("library Common.Types\ntype Cents = Int[1..50000]\n")
    (tmp / "after/types.fox").write_text("library Common.Types\ntype Cents = Int[1..49000]\n")
    compare(tmp / "before/limit.fox", tmp / "after/limit.fox", "Cents")
    # The outer flow's own assertions survive deletion of a nested check.
    target = tmp / "copy"
    shutil.copytree(examples / "review", target)
    child = target / "flow.fox"
    child.write_text(child.read_text().replace("  check possible(Legal.Pending)\n", ""))
    compare(examples / "review/release.fox", target / "release.fox", "Publication")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(work))
