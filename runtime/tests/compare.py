"""Differential checks. From Vowfox root run python3 runtime/tests/compare.py CLI [OLD_CLI]."""
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

META = {'command','diagnostics','exitCode','file','inputLine','status'}
PARTIAL = Path('docs/examples/credit.fox')

def vary(step):
    q = step['request']
    yield q, step['expect']
    for event in ('wake','undo','after','Unknown.Port'):
        yield dict(q, event=event), None
    d = q.get('ageMs',0) + (step['expect'].get('wakeInMs') or 0)
    if d > 0:
        for age in {d-1,d,d+1,2*d+1}:
            for e in ('wake','undo',q['event']):
                yield dict(q, event=e, ageMs=age), None
    for extra in ({'fields': {'extra': 42}}, {'ageMs': -1}, {'ageMs': 10**31},
                  {'stack': [dict(state='fresh')]}, {'unexpected': True}):
        yield dict(q, **extra), None

def batch(args, raw):
    p = subprocess.run(args, input=raw, capture_output=True, timeout=120)
    if p.returncode not in (0,1):
        raise RuntimeError((str(args[0]), p.stderr[:300]))
    lines = [json.loads(line) for line in p.stdout.splitlines()]
    assert len(lines) == len(raw.splitlines()), (args,len(lines),p.stderr[:500])
    return lines, p.returncode

def response(row):
    if row['exitCode']:
        return None
    return {k:v for k,v in row.items() if k not in META}

def same(a,b):
    # JSON booleans and integers are distinct even though True == 1.
    return json.dumps(a,sort_keys=True) == json.dumps(b,sort_keys=True)

def contract(row):
    # The new CLI gives more precise diagnostics on invalid requests.
    if not row['exitCode']:
        return row
    info = [(d['code'],d['severity']) for d in row['diagnostics']]
    return dict(row, diagnostics=info)

def compare(cli, file, path, reference=None):
    pack = subprocess.run([cli,'pack',file], capture_output=True, timeout=120)
    source = re.sub(r'//[^\n]*', '', file.read_text()).lstrip()
    if file == PARTIAL or re.match(r'(library|migrate)\b', source):
        message = 'incomplete step contracts' if file == PARTIAL else 'expected a process or flow'
        assert pack.returncode == 1 and message.encode() in pack.stderr, (file,pack)
        assert not pack.stdout, ('unexpected plan',file)
        reason = (pack.stderr or pack.stdout).decode().splitlines()
        print('EXCLUDED',file,' '.join(reason[:2])[:155])
        return (0,0,0,0,0)
    pack.check_returncode()
    path.write_bytes(pack.stdout)
    plan = json.loads(pack.stdout)
    assert plan['format'] == 'vowfox.turn/4' and plan['source'] == file.read_text()
    if re.match(r'flow\b', source) or re.search(r'(?m)^\s*journal\s', source):
        subprocess.run([cli, 'run', path], input=b'', check=True, timeout=30)
        print('HISTORY',file)
        return 1,0,0,0,0
    cases = json.loads(subprocess.check_output([cli,'cases',file],timeout=120))['cases']
    steps = [s for c in cases for s in c['steps']]
    # Keep every authored expectation in order. Mutations of two steps
    # can erase the only differing field. Send that exact wire input once.
    inputs, seen = [], set()
    for step in steps:
        for q, expected in vary(step):
            wire = json.dumps(q, ensure_ascii=False)
            if expected is not None or wire not in seen:
                inputs.append((q,expected))
                seen.add(wire)
    inputs += [({'state':'fresh','event':e},None) for e in ('wake','undo','after')]
    raw = b''.join(json.dumps(q,ensure_ascii=False).encode()+b'\n' for q,_ in inputs)
    opts = ['decide',file,'--batch','--input','-']
    rows,status = batch([cli,*opts],raw)
    if reference:
        before,code = batch([reference,*opts],raw)
        assert code == status and same(list(map(contract,before)),list(map(contract,rows))), (
            'reference mismatch',file)
    got,code = batch([cli,'run',path],raw)
    accepted = [(q,response(r)) for (q,_),r in zip(inputs,rows,strict=True) if not r['exitCode']]
    if accepted:
        clean = b''.join(json.dumps(q).encode()+b'\n' for q,_ in accepted)
        replies, rc = batch([cli,'run',path],clean)
        assert rc == 0 and same(replies,[a for _,a in accepted]), ('all valid',file)
    diff = good = 0
    for (q,expect),row,value in zip(inputs,rows,got,strict=True):
        target = response(row)
        assert isinstance(value,dict), ('non-object',file,q,value)
        if 'error' in value:
            assert set(value) == {'error'} and isinstance(value['error'],str) and value['error']
            value = None
        if target is not None:
            good += 1
        if expect and expect.get('decision') == 'invalid':
            assert target is None, (file,q,expect,target)
        elif expect:
            assert same(expect,target), (file,q,expect,target)
        if not same(target,value):
            if diff < 3:
                print('MISMATCH',file,q,target,value)
            diff += 1
    diff += int(status != code)
    print('TEST',file,len(steps),good,len(inputs)-good,diff)
    return 1,len(steps),good,len(inputs)-good,diff

def withdrawal(cli, path):
    # Feed the exact returned frame back into both entry points. Withdrawal
    # retracts just that voter's support, even after a duplicate vote.
    source = "docs/examples/approvals.fox"
    path.write_bytes(subprocess.check_output([cli, "pack", source]))
    frame = {"state": "fresh"}
    rows = []
    with subprocess.Popen([cli,'run',path], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for port, fields, reason in [
            ("Desk.Open", dict(first="A", second="B", third="C"), None),
            ("Review.Vote", dict(who="A"), None),
            ("Review.Vote", dict(who="A"), "AlreadyVoted"),
            ("Review.Withdraw", dict(who="A"), None),
            ("Review.Vote", dict(who="B"), None),
            ("Review.Vote", dict(who="D"), "Ineligible"),
            ("Review.Vote", dict(who="A"), None),
        ]:
            line = json.dumps(dict(frame, event=dict(port=port, fields=fields))).encode() + b"\n"
            proc.stdin.write(line)
            proc.stdin.flush()
            reply = json.loads(proc.stdout.readline())
            assert reply.get("reason") == reason
            rows.append((line, reply))
            frame = {k: reply[k] for k in ("state", "fields", "stack", "ageMs")}
        proc.stdin.close()
        assert proc.wait(timeout=10) == 0
    assert all(not r["requests"] and r["state"] == "Voting" for _,r in rows[:-1])
    assert frame["state"] == "Approved"
    assert rows[-1][1]["requests"] == [{"port":"Decisions.Approve", "fields":{}}]
    answers, rc = batch([cli,"decide",source,"--batch","--input","-"], b"".join(q for q,_ in rows))
    assert rc == 0 and same(list(map(response,answers)), [r for _,r in rows])


def main(cli,reference=None):
    files = []
    for folder in ('docs/examples', 'tests/cases', 'runtime/examples'):
        found = sorted(Path(folder).rglob('*.fox'))
        assert found, f'no fixtures in {folder}'
        files.extend(found)
    assert PARTIAL in files
    with tempfile.TemporaryDirectory() as tmp:
        withdrawal(cli,Path(tmp)/'votes.turn')
        rows = [compare(cli,f,Path(tmp)/'test.turn',reference) for f in files]
    counts = [sum(col) for col in zip(*rows)]
    print('TOTAL plans, case steps, accepted, malformed or invalid, differences',*counts)
    if counts[-1] or not counts[0]:
        sys.exit(1)

if __name__ == '__main__':
    main(*sys.argv[1:])
