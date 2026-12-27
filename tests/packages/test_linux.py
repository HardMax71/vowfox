"""Exercise the compact executable with no tools on PATH."""


def test_compact_check(compact, run):
    run("check", "--strict", "examples/limit.vow", "examples/handoff.vow", "examples/refund.vow")
    run("check", "examples/shared.vow")


def test_compact_without_lean(archive, run):
    toolchain = (archive / "lean-toolchain").read_text().strip()
    assert f"Install {toolchain} with Elan" in run("prove", "examples/limit.vow", code=3)


def test_compact_replay(run):
    run("replay", "--exact", "examples/replay/fulfillment.vow",
        "examples/replay/fulfillment.json", "examples/replay/fulfillment.jsonl")
