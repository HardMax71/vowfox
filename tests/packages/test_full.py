"""Exercise the executable that bundles Lean with no tools on PATH."""

import os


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
