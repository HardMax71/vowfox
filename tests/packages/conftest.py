from hashlib import file_digest
import os
import shutil
from pathlib import Path
import tarfile

import pytest


@pytest.fixture(scope="session")
def name():
    return os.environ.get("VOW_PACKAGE", "vow-linux-x86_64")


def verified_asset(name):
    asset = Path("target") / name
    with asset.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
    assert asset.with_name(name + ".sha256").read_text() == f"{digest}  {name}\n"
    return asset


@pytest.fixture(scope="session")
def archive(name, tmp_path_factory):
    root = tmp_path_factory.mktemp("package")
    asset = verified_asset(name + ".tar.gz")
    with tarfile.open(asset) as package:
        package.extractall(root, filter="data")
    return root / name


@pytest.fixture(scope="session")
def compact(name, archive):
    assert name == "vow-linux-x86_64"
    assert (Path("target") / (name + ".tar.gz")).stat().st_size < 100_000_000
    with verified_asset(name).open("rb") as original, (archive / "vow").open("rb") as packed:
        assert file_digest(original, "sha256").digest() == file_digest(packed, "sha256").digest()
    return archive / "vow"


@pytest.fixture(scope="session")
def full(name, archive):
    return shutil.copy(verified_asset(name + "-full"), archive.parent / "full")


@pytest.fixture
def run(vow, archive, name):
    def invoke(*args, executable=archive / "vow", **kwargs):
        if name == "vow-linux-x86_64":
            kwargs.setdefault("env", {"HOME": str(archive.parent), "PATH": "/nonexistent"})
        return vow(*args, executable=executable, cwd=archive, **kwargs)
    return invoke
