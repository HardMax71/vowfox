"""Bind attestation subjects and release assets to the exact files tested in CI."""

from hashlib import file_digest
import os
from pathlib import Path

from metadata import DOWNLOADS


def manifest(directory):
    expected = {*DOWNLOADS, *(name + ".sha256" for name in DOWNLOADS)}
    actual = {asset.name for asset in directory.iterdir()}
    if expected != actual:
        raise ValueError(f"Unexpected or missing release files: {actual ^ expected}")
    for name in sorted(expected):
        asset = directory / name
        if asset.is_symlink() or not asset.is_file():
            raise ValueError(f"Expected regular file {name}")
        with asset.open("rb") as stream:
            digest = file_digest(stream, "sha256").hexdigest()
        line = f"{digest}  {name}"
        if name in DOWNLOADS and (directory / (name + ".sha256")).read_bytes() != (line + "\n").encode():
            raise ValueError(f"Checksum mismatch for {name}")
        yield line


if __name__ == "__main__":
    checksums = "\n".join(manifest(Path("assets")))
    if "CHECKSUMS" in os.environ:
        if checksums != os.environ["CHECKSUMS"]:
            raise ValueError("Downloaded files differ from tested files")
    else:
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("checksums<<EOF", checksums, "EOF", sep="\n", file=out)
