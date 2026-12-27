"""Compute release metadata once, then stamp identical versions on all platforms."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys


DOWNLOADS = (
    "vow-linux-x86_64", "vow-linux-x86_64.tar.gz", "vow-linux-x86_64-full",
    "vow-linux-arm64.tar.gz", "vow-macos-arm64.tar.gz",
)
NOTES = Path("release/notes.md")


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def version(value):
    if not re.fullmatch(r"(?:0|[1-9]\d*)(?:\.(?:0|[1-9]\d*)){2}", value, re.ASCII):
        raise ValueError(f"Expected a three-part version, got {value!r}")
    return tuple(map(int, value.split(".")))


def metadata(current, previous, latest, notes_changed, sha):
    tag = f"v{current}"
    number = version(current)
    if number < version(previous.partition("-")[0]):
        raise ValueError(f"Version decreased from {previous} to {current}")
    if latest and number < version(latest.removeprefix("v").partition("-")[0]):
        raise ValueError(f"Version {current} precedes the latest release {latest}")
    notes = NOTES.read_text().replace("@TAG@", tag)
    for name in DOWNLOADS:
        if f"/releases/download/{tag}/{name})" not in notes:
            raise ValueError(f"Missing download link for {name}")
    pending = tag if latest and latest != tag else ""
    return dict(version=pending, refresh=tag if latest == tag and notes_changed else "",
                label=f"Vowfox {pending or f'development ({sha[:12]})'}", notes=json.dumps(notes))


def prepare():
    import tomllib

    current = tomllib.loads(Path("lakefile.toml").read_text())["version"]
    previous = tomllib.loads(command("git", "show", "HEAD^:lakefile.toml"))["version"]
    latest, changed = "", False
    sha = os.environ["GITHUB_SHA"]
    if os.environ["GITHUB_REF"] == "refs/heads/main" and os.environ["GITHUB_EVENT_NAME"] != "pull_request":
        latest = command("gh", "api", "repos/{owner}/{repo}/releases/latest", "--jq", ".tag_name")
        before = os.environ.get("BEFORE")
        if before and before != "0" * 40:
            changed = bool(command("git", "diff", "--name-only", before, sha, "--", NOTES))
    values = metadata(current, previous, latest, changed, sha)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        for name, value in values.items():
            print(f"{name}={value}", file=out)


def stamp():
    cli = Path("Fox/CLI.lean")
    source = cli.read_text()
    if source.count("Vowfox development") != 1:
        raise ValueError("Expected one Vowfox version placeholder")
    cli.write_text(source.replace("Vowfox development", os.environ["VOW_VERSION"]))


if __name__ == "__main__":
    {"prepare": prepare, "stamp": stamp}[sys.argv[1]]()
