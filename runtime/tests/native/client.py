"""Use the distributed C interface from Python. No generated client or policy code."""
import ctypes as c
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path('docs/examples')


class Client:
    def __init__(self, library, cli, plan):
        self.lib = library
        self.handle = library.vowfox_open(bytes(cli), bytes(plan))
        if not self.handle:
            raise OSError("could not load bundle")

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.lib.vowfox_close(self.handle)

    def send(self, data):
        return self.lib.vowfox_decide(self.handle, data)

    def decide(self, **args):
        return json.loads(self.send(json.dumps(args).encode()))


def recorded(lib, cli, plan, name, source):
    src = ROOT / source
    plan.write_bytes(subprocess.check_output([cli, 'pack', src]))
    mapping = json.loads((ROOT / 'replay' / (name + '.json')).read_text())
    ports = {row['label']: row['port'] for row in mapping['events']}
    defaults = {row['label']: row.get('expect') for row in mapping['events']}
    rows = (ROOT / 'replay' / (name + '.jsonl')).read_text().splitlines()
    with Client(lib, cli, plan) as worker:
        for line in rows:
            trace = json.loads(line, parse_float=str)
            history, seen = [], set()
            saved = dict(history=[])
            for step in trace['events']:
                event = dict(port=ports[step['name']], fields=step.get('fields', {}))
                if 'cases' in trace:
                    row = dict(case=step['case'], afterMs=step['afterMs'], event=event)
                    scope = dict(cases=trace['cases'])
                    reply = worker.decide(**scope, history=history, **row)
                    assert reply['decision'] == step['outcome'], (row, reply)
                    assert reply['states'] == step['states']
                    if name == 'checkout' and event['port'] == 'Cart.Shop.Hold':
                        assert reply['records']['Cart']['wakeInMs'] == 1800001
                        # Payment is late. The clock must fire first.
                        late = worker.decide(cases=1, history=reply['history'], case=1,
                                             afterMs=1800001, event=dict(
                                                 port='Cart.Checkout.Paid', fields=event['fields']))
                        assert 'error' in late, late
                else:
                    # The host de-duplicates transport deliveries before submitting.
                    if 'delivery' in step:
                        if step['delivery'] in seen:
                            continue
                        seen.add(step['delivery'])
                    row = dict(id=step['id'], revision=step['revision'], event=event)
                    scope = {}
                    reply = worker.decide(history=history, **row)
                    outcome = step.get('outcome', defaults[step['name']])
                    if outcome.startswith('reject '):
                        assert reply['decision'] == 'reject' and reply['reason'] == outcome.split()[1]
                    else:
                        assert reply['decision'] == 'commit' and reply['state'] == outcome, reply
                    assert reply['revision'] == len(reply['history'])
                    if row['id'] == 'a':
                        assert reply['credits'] == [dict(receipt='a', amount=4)]
                owner = (dict(populationId=trace['key'], edition='1') if 'cases' in trace
                         else dict(caseId=trace['key'], edition='1'))
                compact = worker.decide(**scope, **saved, scope=owner, **row)
                saved = dict(checkpoint=compact.pop('checkpoint'))
                assert compact == {k: v for k, v in reply.items() if k != 'history'}
                assert reply['requests'] == step['requests'], (reply, step)
                if reply['decision'] == 'commit':
                    history.append(row)
                else:
                    # A blocked or refused row cannot be smuggled into the next prefix.
                    bad = worker.decide(**scope, history=history + [row], **row)
                    assert 'error' in bad, bad
                assert history == reply['history']
            assert 'error' in worker.decide(**scope, history=[{}], **row)
            assert 'error' in worker.decide(**scope, history=history, **row, state='fresh')
            assert 'error' in worker.decide(**scope, **row)
            if 'cases' in trace:
                assert 'error' in worker.decide(cases=0, history=[], **row)
            else:
                assert reply['state'] == 'Done' and reply['fields']['left'] == 15
    print('Recorded decisions:', name)


def simultaneous(lib, cli, plan):
    plan.write_bytes(subprocess.check_output([cli, 'pack', ROOT / 'advanced/paired-checkout.fox']))
    with Client(lib, cli, plan) as worker:
        history = []
        for alias in ('Cart', 'Second'):
            hold = dict(port=f'{alias}.Shop.Hold', fields=dict(session=alias, amount='42.00'))
            r = worker.decide(history=history, cases=1, case=1, afterMs=0, event=hold)
            history = r['history']
        early = worker.decide(history=history, cases=1, case=1, afterMs=1800000, event='Cart.wake')
        assert 'error' in early
        first = worker.decide(history=history, cases=1, case=1, afterMs=1800001, event='Cart.wake')
        assert first['pendingWake'] == dict(case=1, afterMs=0, event='Second.wake')
        assert first['records']['Second']['wakeInMs'] == 0
        assert first['requests'] == [dict(port='Cart.Stock.Release', fields=dict(session='Cart'))]
        args = dict(history=first['history'], cases=1)
        assert 'error' in worker.decide(**args, case=1, afterMs=1, event='Second.wake')
        assert 'error' in worker.decide(**args, case=1, afterMs=0, event=hold)
        second = worker.decide(**args, **first['pendingWake'])
        assert second['pendingWake'] is None
        assert second['requests'] == [dict(port='Second.Stock.Release', fields=dict(session='Second'))]
    print('Simultaneous expiry priority passed')


def recount(lib, cli, plan):
    plan.write_bytes(subprocess.check_output([cli, 'pack', ROOT / 'recount.fox']))
    with Client(lib, cli, plan) as worker:
        history = []
        for name, fields, left in [
            ('Desk.Start', dict(job='J', total=4), 4),
            ('Press.Count', dict(job='J', left=2), 2),
            ('correct', dict(receipt=1, amount=1), 3),
            ('Press.Complete', dict(job='J', left=3), 3),
        ]:
            reply = worker.decide(history=history, cases=1, case=1, afterMs=0,
                                  event=dict(port='Run.' + name, fields=fields))
            assert reply['decision'] == 'commit'
            assert reply['records']['Run']['fields']['left'] == left
            history = reply['history']
        assert reply['finished']
    print('Linked receipt correction passed')


def main(executable, directory):
    cli = Path(executable).resolve()
    ext = 'dylib' if sys.platform == 'darwin' else 'so'
    lib = c.CDLL(str(Path(directory).resolve() / f'libvowfox.{ext}'))
    lib.vowfox_open.argtypes = [c.c_char_p, c.c_char_p]
    lib.vowfox_open.restype = c.c_void_p
    lib.vowfox_close.argtypes = [c.c_void_p]
    lib.vowfox_close.restype = None
    lib.vowfox_decide.argtypes = [c.c_void_p, c.c_char_p]
    lib.vowfox_decide.restype = c.c_char_p
    with tempfile.TemporaryDirectory() as tmp:
        plan = Path(tmp) / 'loaded bundle.turn'
        plan.write_bytes(b'{"format":"vowfox.turn/1"}')
        assert not lib.vowfox_open(bytes(cli), bytes(plan))
        packed = subprocess.check_output([cli, 'pack', ROOT / 'deadline.fox'])
        assert b'vowfox.turn/3' in packed
        plan.write_bytes(packed.replace(b'vowfox.turn/3', b'vowfox.turn/2', 1))
        assert not lib.vowfox_open(bytes(cli), bytes(plan))
        plan.write_bytes(packed)
        with Client(lib, cli, plan) as worker:
            plan.unlink()
            assert worker.send(b'{}\n{}') is None
            assert worker.send(b'\xff') is None
            assert 'error' in json.loads(worker.send(b'{'))
            waiting = dict(state='Waiting', fields={'attempt': 1}, event='Desk.Retry')
            early = worker.decide(**waiting, ageRangeMs=dict(min=299997, max=300000))
            assert early['wakeInRangeMs'] == dict(min=1, max=4)
            assert 'ageMs' not in early
            split = worker.decide(**waiting, ageRangeMs=dict(min=300000, max=300001))
            assert set(split) == {'error'} and split['error'].startswith('inconclusive:')
            for _ in range(1000):
                result = worker.decide(state='Waiting', fields={'attempt': 1}, ageMs=300001,
                                       event='Desk.Retry')
                assert [r['port'] for r in result['requests']] == ['AI.Cancel', 'People.Assign']
                assert result['decision'] == 'reject' and result['state'] == 'Queued'
        for name, source in [('dispatch','dispatch/flow.fox'), ('release','review/release.fox'),
                             ('checkout','advanced/checkout.fox'), ('printing','printing.fox')]:
            recorded(lib, cli, plan, name, source)
        simultaneous(lib, cli, plan)
        recount(lib, cli, plan)


if __name__ == '__main__':
    main(*sys.argv[1:])
