"""Exercise actual line framing, replay and error recovery on a live executable."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path('docs/examples')


@contextmanager
def session(cli, plan):
    with subprocess.Popen([cli, 'run', '--ready', plan], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        assert p.stdout.readline() == b'{"ready":true}\n'
        errors = False

        def send(raw=None, **row):
            nonlocal errors
            data = json.dumps(row, ensure_ascii=False).encode() if raw is None else raw
            p.stdin.write(data + b'\n')
            p.stdin.flush()
            line = p.stdout.readline()
            assert line.endswith(b'\n'), line
            reply = json.loads(line)
            if 'error' in reply:
                assert set(reply) == {'error'} and reply['error']
                errors = True
            return reply

        yield send
        p.stdin.close()
        assert p.stdout.read() == b''
        assert p.wait(timeout=10) == int(errors)


def recorded(cli, plan, name, source):
    src = ROOT / source
    plan.write_bytes(subprocess.check_output([cli, 'pack', src]))
    mapping = json.loads((ROOT / 'replay' / (name + '.json')).read_text())
    ports = {row['label']: row['port'] for row in mapping['events']}
    defaults = {row['label']: row.get('expect') for row in mapping['events']}
    rows = (ROOT / 'replay' / (name + '.jsonl')).read_text().splitlines()
    with session(cli, plan) as send:
        for line in rows:
            trace = json.loads(line, parse_float=str)
            history, seen = [], set()
            saved = dict(history=[])
            for step in trace['events']:
                event = dict(port=ports[step['name']], fields=step.get('fields', {}))
                if 'cases' in trace:
                    row = dict(case=step['case'], afterMs=step['afterMs'], event=event)
                    scope = dict(cases=trace['cases'])
                    reply = send(**scope, history=history, **row)
                    assert reply['decision'] == step['outcome'], (row, reply)
                    assert reply['states'] == step['states']
                    if name == 'checkout' and event['port'] == 'Cart.Shop.Hold':
                        assert reply['records']['Cart']['wakeInMs'] == 1800001
                        # Payment is late. The clock must fire first.
                        late = send(cases=1, history=reply['history'], case=1,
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
                    reply = send(history=history, **row)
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
                compact = send(**scope, **saved, scope=owner, **row)
                saved = dict(checkpoint=compact.pop('checkpoint'))
                assert compact == {k: v for k, v in reply.items() if k != 'history'}
                assert reply['requests'] == step['requests'], (reply, step)
                if reply['decision'] == 'commit':
                    history.append(row)
                else:
                    # A blocked or refused row cannot be smuggled into the next prefix.
                    bad = send(**scope, history=history + [row], **row)
                    assert 'error' in bad, bad
                assert history == reply['history']
            assert 'error' in send(**scope, history=[{}], **row)
            assert 'error' in send(**scope, history=history, **row, state='fresh')
            assert 'error' in send(**scope, **row)
            if 'cases' in trace:
                assert 'error' in send(cases=0, history=[], **row)
            else:
                assert reply['state'] == 'Done' and reply['fields']['left'] == 15
    print('Recorded decisions:', name)


def simultaneous(cli, plan):
    plan.write_bytes(subprocess.check_output([cli, 'pack', ROOT / 'advanced/paired-checkout.fox']))
    with session(cli, plan) as send:
        history = []
        for alias in ('Cart', 'Second'):
            hold = dict(port=f'{alias}.Shop.Hold', fields=dict(session=alias, amount='42.00'))
            r = send(history=history, cases=1, case=1, afterMs=0, event=hold)
            history = r['history']
        early = send(history=history, cases=1, case=1, afterMs=1800000, event='Cart.wake')
        assert 'error' in early
        first = send(history=history, cases=1, case=1, afterMs=1800001, event='Cart.wake')
        assert first['pendingWake'] == dict(case=1, afterMs=0, event='Second.wake')
        assert first['records']['Second']['wakeInMs'] == 0
        assert first['requests'] == [dict(port='Cart.Stock.Release', fields=dict(session='Cart'))]
        args = dict(history=first['history'], cases=1)
        assert 'error' in send(**args, case=1, afterMs=1, event='Second.wake')
        assert 'error' in send(**args, case=1, afterMs=0, event=hold)
        second = send(**args, **first['pendingWake'])
        assert second['pendingWake'] is None
        assert second['requests'] == [dict(port='Second.Stock.Release', fields=dict(session='Second'))]
    print('Simultaneous expiry priority passed')


def recount(cli, plan):
    plan.write_bytes(subprocess.check_output([cli, 'pack', ROOT / 'recount.fox']))
    with session(cli, plan) as send:
        history = []
        for name, fields, left in [
            ('Desk.Start', dict(job='J', total=4), 4),
            ('Press.Count', dict(job='J', left=2), 2),
            ('correct', dict(receipt=1, amount=1), 3),
            ('Press.Complete', dict(job='J', left=3), 3),
        ]:
            reply = send(history=history, cases=1, case=1, afterMs=0,
                                  event=dict(port='Run.' + name, fields=fields))
            assert reply['decision'] == 'commit'
            assert reply['records']['Run']['fields']['left'] == left
            history = reply['history']
        assert reply['finished']
    print('Linked receipt correction passed')


def main(executable):
    cli = Path(executable).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        plan = Path(tmp) / 'loaded bundle.turn'
        packed = subprocess.check_output([cli, 'pack', ROOT / 'deadline.fox'])
        assert b'vowfox.turn/4' in packed
        for version in [b'vowfox.turn/1', b'vowfox.turn/2', b'vowfox.turn/3', b'vowfox.turn/99']:
            plan.write_bytes(packed.replace(b'vowfox.turn/4', version, 1))
            for command in [['run', '--ready'], ['describe']]:
                failed = subprocess.run([cli, *command, plan], input=b'{}\n', capture_output=True)
                assert failed.returncode != 0 and not failed.stdout and failed.stderr, failed
        plan.write_bytes(packed)
        with session(cli, plan) as send:
            plan.unlink()
            for bad in [b'{', b'', b'{}{}']:
                assert 'error' in send(raw=bad)
            assert 'é' in send(state='fresh', event='é')['error']
            waiting = dict(state='Waiting', fields={'attempt': 1}, event='Desk.Retry')
            early = send(**waiting, ageRangeMs=dict(min=299997, max=300000))
            assert early['wakeInRangeMs'] == dict(min=1, max=4)
            assert 'ageMs' not in early
            split = send(**waiting, ageRangeMs=dict(min=300000, max=300001))
            assert split['error'].startswith('inconclusive:')
            for _ in range(1000):
                result = send(**waiting, ageMs=300001)
                assert [r['port'] for r in result['requests']] == ['AI.Cancel', 'People.Assign']
                assert result['decision'] == 'reject' and result['state'] == 'Queued'
        for name, source in [('dispatch','dispatch/flow.fox'), ('release','review/release.fox'),
                             ('checkout','advanced/checkout.fox'), ('printing','printing.fox')]:
            recorded(cli, plan, name, source)
        simultaneous(cli, plan)
        recount(cli, plan)


if __name__ == '__main__':
    main(*sys.argv[1:])
