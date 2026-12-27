"""Coverage, proof verification and application generation."""

import os
from pathlib import Path
import shutil
import subprocess

import pytest


EXAMPLES = Path("examples")
EXCEPTIONS = {"credit.vow", "dispatch/types.vow", "upgrade/map.vow", "rates/upgrade.vow"}


@pytest.mark.parametrize("source", sorted(
    path for path in EXAMPLES.rglob("*.vow") if str(path.relative_to(EXAMPLES)) not in EXCEPTIONS
), ids=str)
def test_complete_examples(vow, source):
    vow("check", "--strict", source)


def test_partial_example(vow, tmp_path):
    source = EXAMPLES / "credit.vow"
    assert "partial  " in vow("check", source)
    assert "error[coverage]" in vow("check", "--strict", source, code=1)
    assert "error[coverage]" in vow("prove", "--out", tmp_path, source, code=1)
    assert not (tmp_path / "Billing_Credits.lean").exists()


def test_flow_requires_assertions_and_checks_timeouts(vow, tmp_path):
    shutil.copy(EXAMPLES / "retry.vow", tmp_path)
    source = tmp_path / "shared.vow"
    body = (EXAMPLES / "shared.vow").read_text().partition("  check ")[0]
    source.write_text(body + "}\n")
    assert "no flow assertions" in vow("prove", source, code=1)
    source.write_text(body + "  check 2 cases always(not deadlock)\n}\n")
    assert "+300001 ms" in vow("check", source, code=1)


@pytest.fixture
def partial(tmp_path):
    source = tmp_path / "limit.vow"
    source.write_text((EXAMPLES / "limit.vow").read_text().partition("contracts complete")[0])
    return source


def test_partial_generation_requires_consent(vow, partial, tmp_path):
    assert "error[coverage]" in vow("generate", "--out", tmp_path, partial, code=1)
    assert not (tmp_path / "App_Shop_Limit.lean").exists()


@pytest.mark.parametrize("action", ["prove", "generate"])
def test_partial_flow_participant(vow, tmp_path, action):
    flow = shutil.copytree(EXAMPLES / "dispatch", tmp_path / "dispatch")
    sale = flow / "sale.vow"
    sale.write_text(sale.read_text().partition("contracts complete")[0])
    error = vow(action, "--out", tmp_path, flow / "flow.vow", code=1)
    assert "Shipping.Sale: incomplete step contracts" in error


@pytest.fixture
def forbid_solver(monkeypatch, tmp_path):
    """Verification must use saved evidence even when a certificate is rejected."""
    def install():
        trap = tmp_path / "z3"
        trap.write_text('#!/bin/sh\ntouch "$(dirname "$0")/called"\nexit 1\n')
        trap.chmod(0o755)
        monkeypatch.setenv("PATH", f"{tmp_path}:{os.environ['PATH']}")

    yield install
    assert not (tmp_path / "called").exists()
    assert not (tmp_path / "ran").exists()


def test_flow_certificate_tracks_imports(vow, tmp_path, forbid_solver):
    flow = shutil.copytree(EXAMPLES / "dispatch", tmp_path / "dispatch")
    source = flow / "flow.vow"
    proof = tmp_path / "Dispatch-Flow.lean"
    vow("prove", "--out", tmp_path, source)
    vow("generate", "--strict", "--out", tmp_path, source)
    forbid_solver()
    vow("verify", source, proof)
    vow("verify", "--strict", source, tmp_path / "App_Dispatch_Flow.proof.lean")
    with (flow / "types.vow").open("a") as types:
        types.write("// changed library\n")
    assert "stale or changed artifact" in vow("verify", source, proof, code=1)


@pytest.mark.parametrize(("action", "file", "artifact", "strict", "issued", "verified"), [
    ("prove", "Shop_Limit.lean", "Shop_Limit.lean", (), "partial proof  ", "0/3 routes"),
    ("generate", "App_Shop_Limit.proof.lean", "App_Shop_Limit.lean", ("--strict",),
     "0/3 routes", "partial proof"),
])
def test_verification_never_executes_supplied_lean(
    vow, partial, tmp_path, forbid_solver, action, file, artifact, strict, issued, verified
):
    proof = tmp_path / file
    assert issued in vow(action, "--allow-partial", "--out", tmp_path, partial)
    assert "error[coverage]" in vow("verify", *strict, partial, proof, code=1)
    forbid_solver()
    assert verified in vow("verify", "--allow-partial", partial, proof)
    with (tmp_path / artifact).open("a") as supplied:
        supplied.write(f'\n#eval IO.FS.writeFile "{tmp_path}/ran" "unexpected"\n')
    error = vow("verify", "--allow-partial", partial, proof, code=1)
    assert "stale or changed artifact" in error


def test_invalid_or_missing_witness(vow, partial, tmp_path, forbid_solver):
    proof = tmp_path / "Shop_Limit.lean"
    vow("prove", "--allow-partial", "--out", tmp_path, partial)
    forbid_solver()
    evidence, _, body = proof.read_text().partition("\n")
    proof.write_text(evidence.replace("[[]", "[[123]", 1) + "\n" + body)
    assert "invalid witness" in vow("verify", "--allow-partial", partial, proof, code=1)
    proof.write_text("-- vow evidence []\n" + body)
    assert "incomplete evidence" in vow("verify", "--allow-partial", partial, proof, code=1)


def test_handoff_round_trip_and_host_callbacks(vow, tmp_path):
    source = EXAMPLES / "handoff.vow"
    application = tmp_path / "App_Help_Handoff.lean"
    vow("generate", "--out", tmp_path, source)
    recovered = tmp_path / "recovered.vow"
    recovered.write_text(vow("extract", "--against", source, application))
    vow("check", "--strict", recovered)
    subprocess.run(["lean", "-o", application.with_suffix(".olean"), application.name],
                   cwd=tmp_path, check=True, timeout=120)
    env = dict(os.environ, LEAN_PATH=f"{tmp_path}:{os.environ['LEAN_PATH']}")
    subprocess.run(["lean", "--run", "examples/HandoffHost.lean"], env=env, check=True, timeout=120)
