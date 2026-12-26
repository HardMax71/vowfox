"""Talk directly to the release integration over JSON-RPC on stdio."""
import json
import os
from pathlib import Path
import subprocess
import sys

source = Path("examples/limit.vow").read_text()
files = {"limit.vow": source}
base = {"files": files, "entry": "limit.vow"}
os.environ["VOW_BIN"] = str(Path(".lake/build/bin/vow").resolve())
cmd = sys.argv[1:] or ["uv", "run", "--script", "integrations/vow_mcp.py"]

with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as server:
    def rpc(method, params, number=None):
        msg = {"jsonrpc": "2.0", "method": method, "params": params}
        if number is not None:
            msg["id"] = number
        print(json.dumps(msg), file=server.stdin, flush=True)
        if number is not None:
            reply = json.loads(server.stdout.readline())
            assert reply["id"] == number and "result" in reply, reply
            return reply["result"]

    def call(name, args, number):
        answer = rpc("tools/call", {"name": name, "arguments": args}, number)
        assert not answer.get("isError"), answer
        return answer["structuredContent"]

    try:
        rpc("initialize", {"clientInfo": {"name": "tests", "version": "1"},
            "protocolVersion": "2025-11-25", "capabilities": {}}, 1)
        rpc("notifications/initialized", {})
        tools = rpc("tools/list", {}, 2)["tools"]
        assert {tool["name"] for tool in tools} == {"check", "prove", "diff", "replay", "decide"}
        assert call("check", base, 3)["status"] == "ok"
        event = {"port": "Desk.Request", "fields": {"amount": 5000}}
        assert call("decide", dict(base, request={"state": "fresh", "event": event}), 4)["state"] == "Review"
        assert call("diff", {"before": files, "after": files, "entry": "limit.vow"}, 5)["status"] == "unchanged"
        mapping = json.loads(Path("examples/replay/limit.json").read_text())
        log = Path("examples/replay/limit.jsonl").read_text()
        assert call("replay", dict(base, mapping=mapping, log=log), 6)["matched"] == 3
        explained = call("decide", dict(base, request={"state": "fresh", "event": event}, explain=True), 9)
        assert explained["explanations"][0]["contracts"][0]["name"] == "AtLimitOrMore"
        covered = call("replay", dict(base, mapping=mapping, log=log, coverage=True), 10)
        assert covered["branchCoverage"]["covered"] == 2
        flow = {p.name: p.read_text() for p in Path("examples/dispatch").glob("*.vow")}
        args = dict(files=flow, entry="flow.vow", coverage=True,
                    mapping=json.loads(Path("examples/replay/dispatch.json").read_text()),
                    log=Path("examples/replay/dispatch.jsonl").read_text())
        report = call("replay", args, 11)["branchCoverage"]
        assert report["blocked"] == {"capacity": 1, "refusal": 1, "finished": 0}
        assert report["participants"]["Pack"]["covered"] == 3
        assert call("prove", base, 7)["status"] == "proved"
        for name in ("../escape.vow", "/outside.vow", "--help", "data.lean"):
            bad = {"entry": name, "files": {name: source}}
            assert rpc("tools/call", {"name": "check", "arguments": bad}, 8)["isError"]
    finally:
        server.stdin.close()
        try:
            server.wait(timeout=6)
        except subprocess.TimeoutExpired:
            server.kill()
            raise
    assert server.returncode == 0
