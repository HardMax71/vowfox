"""Exercise the unpacked release archive away from the build tree."""

import json
import os
from pathlib import Path
import tarfile

import pytest

NAME = os.environ["VOW_PACKAGE"]


@pytest.fixture(scope="session")
def archive(tmp_path_factory):
    root = tmp_path_factory.mktemp("package")
    with tarfile.open(Path("target") / f"{NAME}.tar.gz") as package:
        package.extractall(root, filter="data")
    return root / NAME


@pytest.fixture
def run(vow, archive):
    def invoke(*args, **kwargs):
        return vow(*args, executable=archive / "vow", cwd=archive, **kwargs)
    return invoke


def test_layout(archive, run):
    assert run("--version").strip() == f"Vowfox {os.environ['VOW_VERSION']}"
    for path in [".agents/skills/vowfox/SKILL.md", "integrations/vow_mcp.py", "lean-toolchain", "LICENSE"]:
        assert (archive / path).stat().st_size > 0


def test_stdin(archive, run):
    source = (archive / "examples/limit.vow").read_text()
    report = run("check", "--strict", "--json", "-", input=source)
    assert json.loads(report)["status"] == "ok"


def test_replay(run):
    run("replay", "--exact", "examples/dispatch/flow.vow",
        "examples/replay/dispatch.json", "examples/replay/dispatch.jsonl")


def test_proof(run, tmp_path):
    run("prove", "--out", tmp_path, "examples/limit.vow")
    run("verify", "examples/limit.vow", tmp_path / "Shop_Limit.lean")


@pytest.mark.skipif(NAME != "vow-linux-x86_64", reason="Only this archive includes Z3")
def test_empty_path(archive, run):
    empty = {"PATH": "/nonexistent"}
    run("check", "examples/limit.vow", "examples/handoff.vow", "examples/refund.vow", "examples/shared.vow", env=empty)
    toolchain = (archive / "lean-toolchain").read_text().strip()
    assert f"Install {toolchain} with Elan" in run("prove", "examples/limit.vow", code=3, env=empty)
