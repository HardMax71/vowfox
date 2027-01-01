# /// script
# requires-python = ">=3.11"
# dependencies = ["mcp==2.4.1"]
# ///
"""Local stdio tools for a trusted Vowfox executable. No project filesystem access."""

import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
from typing import Any

from mcp.server import MCPServer
from mcp.server.mcpserver.exceptions import ToolError

server = MCPServer("Vowfox")
binary = shutil.which(os.environ.get("VOWFOX_BIN", "vowfox"))
if not binary:
    raise SystemExit("Set VOWFOX_BIN to the Vowfox executable or add vowfox to PATH.")
VOWFOX = str(Path(binary).resolve())
Object = dict[str, Any]


def run(command: str, *args: str, projects: dict[str, dict[str, str]],
        data: dict[str, str] | None = None) -> Object:
    with tempfile.TemporaryDirectory(prefix="vowfox-") as directory:
        root = Path(directory)
        for folder, files in projects.items():
            (root / folder).mkdir()
            for name, source in files.items():
                if not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*\.fox", name):
                    raise ToolError("Supply sibling .fox files using plain filenames.")
                with (root / folder / name).open("x", encoding="utf-8") as f:
                    f.write(source)
        for name, content in (data or {}).items():
            (root / name).write_text(content, encoding="utf-8")
        with subprocess.Popen([VOWFOX, command, "--json", *args], cwd=root,
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, start_new_session=True) as proc:
            try:
                output, _ = proc.communicate(timeout=90)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                raise ToolError("Vowfox exceeded 90 seconds. No result established.") from None
        try:
            result = json.loads(output)
        except ValueError:
            raise ToolError("Invalid response. Check VOWFOX_BIN and the Vowfox version.") from None
        invalid_history = command == "replay" and "--history" in args and result.get("status") == "invalid"
        expected = (0, 1, 2, 3) if invalid_history else (0, 1, 3)
        if proc.returncode != result["exitCode"] or proc.returncode not in expected:
            raise ToolError("Unexpected Vowfox response. Check the installed version.")
        return result


def project(files: dict[str, str], entry: str, folder: str = "project") -> str:
    if entry not in files:
        raise ToolError("Include the entry in files.")
    return f"{folder}/{entry}"


@server.tool()
def check(files: dict[str, str], entry: str, strict: bool = True,
          approved: dict[str, str] | None = None) -> Object:
    """Checks a business rule (refund limit, approval, timeout, retry, handoff) against its expected
    outcomes and finds an input where they disagree. Takes Fox source by filename with its imports.
    For a handler rewrite supply approved from a separately protected revision, with the same entry
    and its own imports. This strictly checks both inputs and rejects changed obligations.
    """
    if approved is not None:
        if not strict:
            raise ToolError("A protected comparison requires strict checks.")
        return run("check", "--against", project(approved, entry, "approved"), project(files, entry),
                   projects={"approved": approved, "project": files})
    return run("check", *(["--strict"] if strict else []), project(files, entry),
               projects={"project": files})


@server.tool()
def prove(files: dict[str, str], entry: str) -> Object:
    """Proves in Lean that a business rule always meets its stated outcomes. The rule must be fully
    covered. The proof itself isn't saved.
    """
    return run("prove", project(files, entry), projects={"project": files})


@server.tool()
def describe(files: dict[str, str], entry: str) -> Object:
    """Inspect the decision interface of a fully covered process, journal or linked flow.
    Supply the entry and its sibling .fox files. Read the optional policy version, events, states and outgoing requests
    before building a request for decide. Declarations alone do not establish which events
    can commit in a particular state. This source check does not certify a deployed plan.
    """
    return run("describe", "--source", project(files, entry), projects={"project": files})


@server.tool()
def decide(files: dict[str, str], entry: str, request: Object, explain: bool = False) -> Object:
    """Simulates one event against a business rule, such as a refund at the limit or an answer after
    the deadline. For ordinary processes only, set explain to include the rules and contracts for each answer.
    """
    return run("decide", *(["--explain"] if explain else []), project(files, entry), "--input", "input.json",
               projects={"project": files}, data={"input.json": json.dumps(request)})


@server.tool()
def diff(before: dict[str, str], after: dict[str, str], entry: str,
         exact: bool = False) -> Object:
    """Compare processes or linked flows using the same entry name and each version's dependencies.
    Read execution_trace for differences from fresh, wakeOrder for a disputed wake and
    afterScheduling for a displaced arrival. With exact=true check typed executions from fresh, excluding written
    requirements and migration. For child substitution, read checks[].offers, deliveryBlocks,
    children[].inputBlocks and capacities together. Keep each block in order, including repeats.
    Case closure compares all participants of one case before applying shared capacity.
    For journal decision agreement, report the progress event and authorities.
    For a journal_trace, try retryChecks immediately before the final post in probe.request.
    Preserve the IDs and actors. Only commits enter history.
    For symbolic guards, linked and journal decision agreement,
    cells counts the combinations checked after excluding impossible ones from booleanCells.
    When present, outputCells counts checked combinations with different expressions
    proved to give the same fields and ordered requests for every input in the combination.
    An inconclusive search does not establish equivalence.
    """
    return run("diff", *(["--exact"] if exact else []), project(before, entry, "before"), project(after, entry, "after"),
               projects={"before": before, "after": after})


@server.tool()
def ask(candidates: list[dict[str, str]], entry: str, panel: list[Object] | None = None,
        auto: bool = False) -> Object:
    """Choose a question for 2 to 8 alternative file sets. Set auto to discover examples.
    Each panel row has a request and optionally an observed reply or confirmed facts
    with provenance (kind client or log and a ref). Generated replies are hypotheses.
    Read evidenceComparison.changes for facts each alternative loses or gains
    against the first candidate, including contradictions. Logs describe behaviour.
    A requirement with provenance is carried separately for human review.
    """
    panel = panel or []
    if not 2 <= len(candidates) <= 8 or len(panel) > 128 or (not auto and not panel):
        raise ToolError("Supply 2 to 8 candidates and up to 128 lines. Use auto for an empty panel.")
    projects = {f"candidate{i}": files for i, files in enumerate(candidates, 1)}
    paths = [project(files, entry, folder) for folder, files in projects.items()]
    return run("ask", *(["--auto"] if auto else []), "--input", "panel.jsonl", *paths, projects=projects,
               data={"panel.jsonl": "\n".join(map(json.dumps, panel))})


@server.tool()
def review_migration(before: dict[str, str], after: dict[str, str], entry: str, snapshot: Object,
                     entitlements: str | None = None, layout: str | None = None,
                     source: Object | None = None) -> Object:
    """Check a full roster and compare the reviewed and current snapshots before migrating.
    For an independent check, supply source with roster, current and, for flows, populationId.
    Supply independently approved Fox migration contract text in entitlements
    to permit specific quantity changes. For ordinary renames or reversible conversions,
    supply Fox migration text in layout. Omit both for exact agreement.
    With layout, optional snapshot.callGapMs has integer min and max bounds
    between public calls in a witness. The first call may wait from the cut.
    These bounds cannot authorise a replacement.
    For a journal witness, start at rootCaseId and run steps in order, inserting
    retryChecks before the last step. incompatiblePost identifies an accepted edit
    the target can no longer represent. For a linked witness, rerun with the original snapshot. A failed
    review omits the candidate checkpoint from the trace.
    Read only. The caller authenticates the data and handles atomic publication.
    """
    data = {"snapshot.json": json.dumps(snapshot)}
    args = []
    if layout is not None and entitlements is not None:
        raise ToolError("A layout change and a payment promise require separate reviews.")
    if layout is not None:
        data["layout.fox"] = layout
        args = ["--map", "layout.fox"]
    elif entitlements is not None:
        data["rights.fox"] = entitlements
        args = ["--entitlements", "rights.fox"]
    if source is not None:
        data["source.json"] = json.dumps(source)
        args = ["--against", "source.json", *args]
    return run("migrate", "--review", "snapshot.json", *args, project(before, entry, "before"),
               project(after, entry, "after"), projects={"before": before, "after": after}, data=data)


@server.tool()
def replay(files: dict[str, str], entry: str, mapping: Object, log: str,
           coverage: bool = False) -> Object:
    """Replays a log of past events, retries and duplicates included, through a business rule and
    shows where outcomes or requests differ. Keep the original JSON Lines text for decimals.

    Set coverage to see missed branches per process or flow participant and blocked batches.
    """
    return run("replay", "--exact", *(["--coverage"] if coverage else []),
               project(files, entry), "map.json", "log.jsonl",
               projects={"project": files}, data={"map.json": json.dumps(mapping),
               "log.jsonl": log})


@server.tool()
def replay_history(files: dict[str, str], entry: str, history: str) -> Object:
    """Check up to 256 completed calls per ordinary case. Pass JSON with initial, calls
    and optional links. For independent cases only, use a cases array with distinct
    caseId values and up to 1024 calls total. Links stay within each case.
    Give each call id, event, fromMs, toMs and either the
    full observed reply or confirmed facts. Times start at the initial snapshot.
    An ambiguous history has both a matching and a contrary schedule. Do not execute
    the proposed work. Use redacted data.
    """
    return run("replay", "--history", project(files, entry), "history.json",
               projects={"project": files}, data={"history.json": history})


if __name__ == "__main__":
    server.run(transport="stdio")
