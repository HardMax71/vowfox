"""Exercise both standalone executables with no tools on PATH."""

import os


def test_compact_check(compact, run):
    run("check", "--strict", "examples/limit.vow", "examples/handoff.vow", "examples/refund.vow")
    run("check", "examples/shared.vow")


def test_compact_without_lean(archive, run):
    toolchain = (archive / "lean-toolchain").read_text().strip()
    assert f"Install {toolchain} with Elan" in run("prove", "examples/limit.vow", code=3)


def test_compact_replay(run):
    run("replay", "--exact", "examples/replay/fulfillment.vow",
        "examples/replay/fulfillment.json", "examples/replay/fulfillment.jsonl")


def test_full_without_lean(full, run, tmp_path):
    assert run("--version", executable=full).strip() == os.environ["VOW_VERSION"]
    run("prove", "--out", tmp_path, "examples/refund.vow", executable=full)
    assert (tmp_path / "Shop_Returns.lean").stat().st_size > 0


def test_full_verifies_compact_certificate(archive, full, run, tmp_path):
    host = dict(os.environ, XDG_DATA_HOME=str(archive.parent / ".local/share"))
    run("prove", "--out", tmp_path, "examples/limit.vow", env=host)
    proof = tmp_path / "Shop_Limit.lean"
    assert proof.stat().st_size > 0
    run("verify", "examples/limit.vow", proof, executable=full)
