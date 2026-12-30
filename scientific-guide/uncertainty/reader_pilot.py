"""Build the eight reader forms from the protocol. No reader answers or identifiers."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from frontiers import call, examples, pack, request, revised_legacy, run

guide = Path(__file__).with_name("reader-pilot.md")
instructions = """Use the material provided for each question. You may refer back to it.
Work without a compiler or assistant. Record the decisions, the work requested in order
and any remaining right or limit on your conclusion. You can answer “cannot tell”.
Give a confidence rating from 0 to 100 for each task before receiving feedback."""


def materials():
    protocol = guide.read_text().split("## Scoring key")[0]
    tasks = {}
    for part in re.split(r"^## (?=[A-D]\. )", protocol, flags=re.M)[1:]:
        title, spec, prose, question = part.strip().split("\n\n")
        source = (examples / re.search(r"\(cases/(\w+\.fox)\)", spec)[1]).read_text()
        versions = [source, revised_legacy(source)] if title[0] == "C" else [source]
        fox = "\n\n".join("```fox\n" + v.rstrip() + "\n```" for v in versions)
        tasks[title[0]] = (title[3:], dict(F=fox, P=prose.removeprefix("**P** ")), question)
    forms = []
    for order, first, second in re.findall(r"^\| ([A-D ]+) \| ([FP ]+) \| ([FP ]+) \|$", protocol, re.M):
        for choices in (first, second):
            forms.append(list(zip(order.split(), choices.split(), strict=True)))
    assert len(forms) == 8 and len(tasks) == 4
    for form in forms:
        assert sorted(t for t, _ in form) == list("ABCD") and sorted(f for _, f in form) == list("FFPP")
    # Each task occurs once in each position under each representation.
    for position in zip(*forms):
        assert len(set(position)) == 8
    # Every ordered pair of consecutive tasks occurs twice in the block.
    pairs = Counter((a, b) for form in forms for (a, _), (b, _) in zip(form, form[1:]))
    assert len(pairs) == 12 and set(pairs.values()) == {2}
    return tasks, forms


def prepare(folder):
    tasks, forms = materials()
    folder.mkdir()
    with (folder / "facilitator.csv").open("x", newline="") as output:
        table = csv.writer(output)
        table.writerow(["form", "position", "task", "representation", "decision", "ordered_work",
                        "right_or_limit", "confidence", "elapsed_seconds"])
        for n, form in enumerate(forms, 1):
            pages = [f"# Decisions and requested work · Form {n}", instructions]
            for i, (task, representation) in enumerate(form, 1):
                title, versions, question = tasks[task]
                pages.extend([f"## {i}. {title}", versions[representation], question,
                              "Decisions\n\nOrdered work\n\nRemaining right or limitation\n\nConfidence (0–100)"])
                table.writerow([n, i, task, representation] + [""] * 5)
            text = "\n\n".join(pages) + "\n"
            assert text.count("**Question**") == 4 and "Scoring key" not in text
            for key, choice in form:
                _, versions, _ = tasks[key]
                assert versions[choice] in text and versions["P" if choice == "F" else "F"] not in text
            (folder / f"form-{n}.md").write_text(text)


def replay(root):
    # The companion studies check the stale timer and fresh versus imported jobs.
    # Here exercise the actual sequences for the correction and evidence tasks.
    def history(name, steps):
        plan = pack(examples / (name + ".fox"), root)
        state, fields = "fresh", {}
        for port, values, decision, work in steps:
            row, = run(plan, [request(port, state, fields, **values)])
            assert (row["decision"], row["requests"]) == (decision, work), row
            state, fields = row["state"], row["fields"]
    for deliberate in (True, False):
        flags = dict(band="Middle", withinLimit=True, deliberate=deliberate)
        steps = [("Reviewer.Classify", flags, "commit", [])]
        if deliberate:
            steps.append(("Owner.Adjust", {}, "reject", []))
        steps.extend([("Owner.Notify", {}, "commit", [dict(port="Office.Report", fields={})]),
                      ("Owner.Adjust", {}, "reject", []), ("Owner.Notify", {}, "reject", [])])
        history("correction", steps)
    history("assessment", [
        ("Panel.Score", dict(value=2, cited=False), "reject", []),
        ("Panel.Score", dict(value=2, cited=True), "commit", [dict(port="Summary.Publish", fields=dict(value=2))]),
        ("Panel.Score", dict(value=1, cited=True), "reject", [])])
    changed = root / "revised.fox"
    changed.write_text(revised_legacy((examples / "legacy.fox").read_text()))
    call("check", "--strict", changed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write to a new directory, otherwise check in temporary storage")
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        replay(Path(work))
        prepare(args.out or Path(work) / "forms")
    print("Eight balanced forms checked. No participant responses collected.")
