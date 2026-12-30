"""Print and check the fieldless single-component fragment of v0.2.0."""
from collections import deque
import json
from pathlib import Path
import re
import subprocess
from realize import Answer, Inconclusive, Table, verify

def require(check, msg):
    if not check:
        raise AssertionError(msg)

def layout(table):
    if len(table.entry) != 1 or any(table.mode):
        raise Inconclusive("the standalone emitter expects one entry and no readout")
    initial = next(iter(table.entry.values()))
    alphabet = sorted({e for row in table.cells for e in row})
    if not any(table.at(initial, e)[0].commit for e in alphabet):
        raise Inconclusive("strict standalone certification requires an opening")
    queue = deque([initial])
    ordinary = {}
    while queue:
        s = queue.popleft()
        for e in alphabet:
            o, t = table.at(s, e)
            if o.commit and t not in ordinary:
                ordinary[t] = "S" + str(t)
                queue.append(t)
    return initial, alphabet, ordinary

def emit(table):
    first, alphabet, names = layout(table)
    work = sorted({w for row in table.cells for o, t in row.values() for w in o.work})
    reasons = {o.reason for row in table.cells for o, t in row.values() if not o.commit}
    for v in [*alphabet, *work, *reasons]:
        if not re.fullmatch("[A-Z][A-Za-z0-9]*", v):
            raise Inconclusive("requires a typed naming map")
    src = ["module Study.Clock", "key CaseId", "source Input = " + " | ".join(alphabet)]
    if work:
        src.append("sink Work = " + " | ".join(work))
    src += ["", "process Monitor by CaseId {", "  state " + " | ".join(names.values())]
    contracts = []
    for s, tag in [(first, "fresh"), *names.items()]:
        if tag != "fresh":
            src.append(f"  in {tag} {{")
        for e in alphabet:
            o, t = table.at(s, e)
            head = "  start " if tag == "fresh" else "    on "
            if o.commit:
                action = names[t] + "".join(f" emit Work.{w}" for w in o.work)
                ws = ", ".join(f"Work.{w}" for w in o.work)
                claim = f"commit {names[t]} requests exactly [{ws}]"
            else:
                action = claim = f"reject {o.reason}"
            src.append(f"{head}Input.{e} -> {action}")
            contracts.append(f"contract Route{len(contracts)} {{ in {tag} on Input.{e} must {claim} }}")
        if tag != "fresh":
            src.append("  }")
    src += ["  otherwise reject Unavailable", "}", "", "contracts complete", *contracts]
    return "\n".join(src) + "\n"

def compare(proc, role, witness, file, cli):
    """Treat the executable as a candidate; rebuild its entire answer graph."""
    first, alphabet, names = layout(witness)
    source = Path(file)
    require(source.read_text() == emit(witness), "saved source differs from synthesis")
    def run(*cmd, data=None):
        p = subprocess.run([cli, *cmd], input=data, capture_output=True, text=True)
        if p.returncode:
            raise RuntimeError((p.stderr + p.stdout)[:800])
        return p.stdout
    require(run("--version").strip() == "Vowfox v0.2.0", "wrong executable")
    run("check", "--strict", str(source))
    tags = ["fresh", *names.values()]
    rows = [(s, e) for s in tags for e in alphabet]
    batch = "".join(json.dumps(dict(state=s, fields={}, ageMs=0,
                 event=dict(port="Input." + e, fields={}))) + "\n" for s, e in rows)
    out = run("decide", str(source), "--batch", "--input", "-", data=batch).splitlines()
    require(len(out) == len(rows), "wrong number of replies")
    cells = [{} for tag in tags]
    for i, ((s, e), text) in enumerate(zip(rows, out), 1):
        a = json.loads(text)
        require(a["inputLine"] == i and a["status"] == "ok" and not a["fields"] and
                a["wakeInMs"] is None and not a["stack"] and len(a["answers"]) == 1, a)
        require(a["decision"] in ("commit", "reject"), a)
        require(all(not w["fields"] and w["port"].startswith("Work.") for w in a["requests"]), a)
        obs = Answer(a["decision"] == "commit",
                     tuple(w["port"][5:] for w in a["requests"]), a.get("reason", ""))
        cells[tags.index(s)][e] = (obs, tags.index(a["state"]))
        original = first if s == "fresh" else int(s[1:])
        o, t = witness.at(original, e)
        require((obs, a["state"]) == (o, names[t] if o.commit else s), (i, a))
    actual = Table(dict.fromkeys(witness.entry, 0), [""] * len(tags), cells)
    mismatch = verify(proc, role, actual)
    require(mismatch is None, mismatch)
    print(f"v0.2.0 strict check and candidate graph passed for {len(rows)} compiled cells.")
