"""Run a real Vowfox executable and distinguish rejection from a crash."""

from pathlib import Path
import subprocess

import pytest


@pytest.fixture
def vow():
    binary = Path(".lake/build/bin/vow").resolve()

    def invoke(*args, executable=binary, code=0, **kwargs):
        result = subprocess.run(
            [executable, *args], text=True, capture_output=True, timeout=1500, **kwargs
        )
        assert result.returncode == code, result.stdout + result.stderr
        return result.stdout + result.stderr

    return invoke
