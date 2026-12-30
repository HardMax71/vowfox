"""Two deliberately wrong transition tables illustrating the limits of partial evidence."""
from argparse import ArgumentParser
from pathlib import Path
from check import FRESH, STATES, WORD, require, run, table


def replay(cells, start, attempts):
    replies = []
    for e in attempts:
        obs, start = cells[start, e]
        replies.append(obs)
    return replies


def main(cli):
    require(run(cli, "--version").strip() == "Vowfox v0.2.0", "version mismatch")
    original = table(cli)
    # Mutations affect in-memory copies of the CLI answers only.
    reset = original.copy()
    for r in range(1, 21):
        reset[("F", r), "FeeReply"] = ("Accepted", ("A", 20))
    for p in "AB":
        require(reset[(p, 1), "Day"] == ("Exhausted", ("Miss", 0)), p)
    word = ("Day", "Fee", "FeeReply") + ("Day",) * 19
    correct = replay(original, ("A", 20), word)
    wrong = replay(reset, ("A", 20), word)
    require(correct[:-1] == wrong[:-1] and correct[-1] == "Exhausted" and wrong[-1] == "Tick",
            (correct, wrong))
    print("Both last-day branches agree. Resetting on FeeReply first differs on request 22")
    print("of Day, Fee, FeeReply, Day^19 from A(20). Expected Exhausted, saw Tick.")

    refuse = original.copy()
    for s in [FRESH, *STATES]:
        refuse[s, "Determine"] = ("-", s)
        require(replay(refuse, s, WORD) == replay(original, s, WORD), s)
    require(replay(original, ("A", 20), ["Determine"]) == ["Timely"], "expected Timely")
    require(replay(refuse, ("A", 20), ["Determine"]) == ["-"], "expected refusal")
    print("All 103 identification logs agree after replacing Determine with refusal.")
    print("From A(20), a single Determine then separates the tables.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    main(parser.parse_args().cli.resolve())
