"""Exercise the unpacked CLI away from the build tree on every platform."""

import json
import os

import pytest


def test_archive_layout(archive, run):
    assert run("--version").strip() == os.environ["VOW_VERSION"]
    for path in [".agents/skills/vowfox/SKILL.md", "integrations/vow_mcp.py", "lean-toolchain", "LICENSE"]:
        assert (archive / path).stat().st_size > 0


def test_stdin(archive, run):
    source = (archive / "examples/limit.vow").read_text()
    report = run("check", "--strict", "--json", "-", input=source)
    assert json.loads(report)["status"] == "ok"


def test_replay(run):
    run("replay", "--exact", "examples/dispatch/flow.vow",
        "examples/replay/dispatch.json", "examples/replay/dispatch.jsonl")


def test_native_proof(name, run, tmp_path):
    if name == "vow-linux-x86_64":
        pytest.skip("Checked against the offline executable in test_linux.py")
    run("prove", "--out", tmp_path, "examples/limit.vow")
    run("verify", "examples/limit.vow", tmp_path / "Shop_Limit.lean")
