from hashlib import sha256
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path("release").resolve()))
from manifest import manifest
from metadata import DOWNLOADS, metadata


@pytest.mark.parametrize(("latest", "changed", "version", "refresh"), [
    ("", True, "", ""),
    ("v1.0.0", True, "v1.0.1", ""),
    ("v1.0.1", True, "", "v1.0.1"),
    ("v1.0.1", False, "", ""),
])
def test_release_or_refresh(latest, changed, version, refresh):
    result = metadata("1.0.1", "1.0.0", latest, changed, "cafef00d")
    assert result["version"] == version
    assert result["refresh"] == refresh
    assert result["label"] == ("Vowfox v1.0.1" if version else "Vowfox development (cafef00d)")
    assert "@TAG@" not in result["notes"]


@pytest.mark.parametrize(("current", "previous", "latest"), [
    ("1.0.2", "1.0.10", ""),
    ("1.0.2", "1.0.0", "v1.1.0"),
    ("1.02.0", "1.0.0", ""),
    ("1.0.0-alpha", "1.0.0", ""),
])
def test_invalid_or_decreasing_version(current, previous, latest):
    with pytest.raises(ValueError):
        metadata(current, previous, latest, False, "cafef00d")


@pytest.fixture
def assets(tmp_path):
    for name in DOWNLOADS:
        (tmp_path / name).write_bytes(name.encode())
        digest = sha256(name.encode()).hexdigest()
        (tmp_path / (name + ".sha256")).write_text(f"{digest}  {name}\n")
    return tmp_path


def test_manifest_covers_all_downloads_and_checksums(assets):
    lines = list(manifest(assets))
    assert len(lines) == 10
    for line in lines:
        digest, name = line.split("  ")
        assert digest == sha256((assets / name).read_bytes()).hexdigest()


@pytest.mark.parametrize("name", ["vow-linux-x86_64", "vow-linux-x86_64.sha256", "vow-surprise"])
def test_modified_or_unexpected_asset_is_rejected(assets, name):
    (assets / name).write_bytes(b"changed")
    with pytest.raises(ValueError):
        list(manifest(assets))
