"""Measure compact wire sizes and exhibit the information lost by dropping a journal."""
import json
from pathlib import Path
import subprocess
import tempfile

cli = ".lake/build/bin/vowfox"


def event(index, key=None):
    if index == 0:
        request = dict(port="Desk.Start", fields=dict(job="J", total=1000))
    else:
        request = dict(port="Press.Count", fields=dict(job="J", left=1000-index))
    return dict(id=key or f"r{index}", revision=index, event=request)


def wire(row):
    return json.dumps(row, separators=(",", ":"), sort_keys=True).encode()


def run():
    panel = []
    sizes = [1, 16, 64, 256, 512]
    for n in sizes:
        panel.append(dict(history=[event(i) for i in range(n)], **event(n)))
    for key in ("first", "other"):
        history = [event(0), event(1, key)]
        panel.append(dict(history=history, id="edit", revision=2,
                          event=dict(port="correct", fields=dict(actor="Press", receipt="first", amount=2))))
    with tempfile.TemporaryDirectory() as directory:
        bundle = Path(directory) / "print.turn"
        bundle.write_bytes(subprocess.check_output([cli, "pack", "docs/examples/printing.fox"], timeout=60))
        output = subprocess.check_output([cli, "run", bundle], timeout=120,
                                         input=b"".join(wire(r)+b"\n" for r in panel))
    replies = list(map(json.loads, output.splitlines()))
    assert len(panel) == len(replies)
    for n, request, reply in zip(sizes, panel[:-2], replies[:-2], strict=True):
        assert reply["revision"] == n+1 and reply["fields"]["left"] == 1000-n
        assert reply["history"] == request["history"] + [event(n)]
        print(f"{n} prior commits, {len(wire(request))} input bytes, {len(wire(reply))} output bytes")
    good, missing = replies[-2:]
    assert good["decision"] == "commit" and missing["decision"] == "reject", (good, missing)
    print("Equal counts, jobs and revisions, different receipt IDs:", good["decision"], missing["reason"])


if __name__ == "__main__":
    run()
