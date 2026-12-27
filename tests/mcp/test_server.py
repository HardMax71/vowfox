"""Exercise the shipped uv entry point with the official MCP stdio client."""

import json
import os
from pathlib import Path

from mcp import ClientSession, StdioServerParameters, stdio_client
import pytest


pytestmark = pytest.mark.anyio
SOURCE = Path("examples/limit.vow").read_text()
LIMIT = {"files": {"limit.vow": SOURCE}, "entry": "limit.vow"}
REQUEST = {"state": "fresh", "event": {"port": "Desk.Request", "fields": {"amount": 5000}}}


@pytest.fixture(scope="module")
def anyio_backend():
    return "asyncio"


@pytest.fixture(scope="module")
async def client(anyio_backend):
    parameters = StdioServerParameters(
        command="uv", args=["run", "--script", "integrations/vow_mcp.py"],
        env=dict(os.environ, VOW_BIN=str(Path(".lake/build/bin/vow").resolve())),
    )
    async with stdio_client(parameters) as streams, ClientSession(*streams) as session:
        await session.initialize()
        yield session


async def call(client, name, **args):
    reply = await client.call_tool(name, args)
    assert not reply.is_error, reply.content
    return reply.structured_content


def replay(example):
    base = Path("examples/replay") / example
    return dict(mapping=json.loads(base.with_suffix(".json").read_text()),
                log=base.with_suffix(".jsonl").read_text())


async def test_tools(client):
    tools = await client.list_tools()
    assert {tool.name for tool in tools.tools} == {"check", "prove", "diff", "replay", "decide"}


async def test_check(client):
    assert (await call(client, "check", **LIMIT))["status"] == "ok"


async def test_prove(client):
    assert (await call(client, "prove", **LIMIT))["status"] == "proved"


async def test_identical_processes(client):
    reply = await call(client, "diff", before=LIMIT["files"], after=LIMIT["files"], entry=LIMIT["entry"])
    assert reply["status"] == "unchanged"


async def test_decision_at_limit(client):
    assert (await call(client, "decide", **LIMIT, request=REQUEST))["state"] == "Review"
    explained = await call(client, "decide", **LIMIT, request=REQUEST, explain=True)
    assert explained["explanations"][0]["contracts"][0]["name"] == "AtLimitOrMore"


async def test_replay_process(client):
    report = await call(client, "replay", **LIMIT, **replay("limit"))
    assert report["matched"] == 3
    covered = await call(client, "replay", **LIMIT, **replay("limit"), coverage=True)
    assert covered["branchCoverage"]["covered"] == 2


async def test_replay_flow(client):
    files = {path.name: path.read_text() for path in Path("examples/dispatch").glob("*.vow")}
    reply = await call(client, "replay", files=files, entry="flow.vow", coverage=True, **replay("dispatch"))
    coverage = reply["branchCoverage"]
    assert coverage["blocked"] == {"capacity": 1, "refusal": 1, "finished": 0}
    assert coverage["participants"]["Pack"]["covered"] == 3


@pytest.mark.parametrize("name", ["../escape.vow", "/outside.vow", "--help", "data.lean"])
async def test_invalid_filenames(client, name):
    reply = await client.call_tool("check", {"entry": name, "files": {name: SOURCE}})
    assert reply.is_error
