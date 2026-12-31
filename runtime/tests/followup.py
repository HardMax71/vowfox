"""Keep the whole clock state through a tied wake and two subsequent reminders."""
from pathlib import Path
import shutil
import tempfile

from checkpoints import call, run
from review import certificate, population, review


def main(tmp):
    old = Path("scientific-guide/uncertainty/followup/flow.fox")
    new = tmp / "shorter/flow.fox"
    shutil.copytree(old.parent, new.parent)
    handoff = new.parent / "handoff.fox"
    shorter = handoff.read_text().replace("5min", "4min")
    handoff.write_text(shorter)
    a, b = tmp / "old.turn", tmp / "new.turn"
    a.write_text(call("pack", old))
    b.write_text(call("pack", new))

    def step(plan, checkpoint, event, delay=0, edition=1):
        scope = dict(populationId="desks", edition=str(edition))
        args = dict(checkpoint=checkpoint) if checkpoint else dict(history=[])
        answer, = run(plan, dict(args, scope=scope, cases=1, case=1, afterMs=delay, event=event))
        return answer.pop("checkpoint"), answer

    def snapshot(cp, n):
        batch = population([dict(caseId="one", revision=n)], checkpoint=cp)
        return dict(batch, populationId="desks")

    open_cp, _ = step(a, None, "Start.Desk.Open")
    review(old, new, snapshot(open_cp, 1), code=1)
    cp, first = step(a, open_cp, "A.wake", 300001)
    assert first["pendingWake"]["event"] == "B.wake"
    locked = snapshot(cp, 2)
    approved = review(old, new, locked)
    method = "follow-up timer closure"
    assert approved["checks"] == [dict(method=method, states=5, transitions=25)]
    certificate(tmp, old, new, locked, approved, "linked")
    replacement = approved["replacement"]["checkpoint"]

    def after(plan, saved, version):
        def resume(state, event, dt=0):
            return step(plan, state, event, dt, version)

        both, wake = resume(saved, "B.wake")
        if version == 1:
            assert review(old, new, snapshot(both, 3))["checks"][0]["method"] == method
        active, close = resume(both, "A.Desk.Close", 60000)
        if version == 1:
            result = review(old, new, snapshot(active, 4))
            moved = result["replacement"]["checkpoint"]
            assert step(b, moved, "B.wake", 1, 2)[1] == resume(active, "B.wake", 1)[1]
        _, remind = resume(active, "B.wake", 1)
        assert [x["port"] for x in remind["requests"]] == ["B.Human.Remind"]
        late, alert = resume(both, "A.wake", 60001)
        assert alert["pendingWake"]["event"] == "B.wake"
        _, last = resume(late, "B.wake")
        return wake, close, remind, alert, last

    assert after(a, cp, 1) == after(b, replacement, 2)
    handoff.write_text(shorter.replace(" emit Human.Remind", "").replace("[Human.Remind]", "[]"))
    loss = review(old, new, locked, code=1)
    trace = loss["witness"]["steps"]
    assert [(s["event"], s["afterMs"]) for s in trace] == [("B.wake", 0), ("A.wake", 60001)]
    last = trace[-1]
    assert last["beforeReply"]["requests"][0]["port"] == "A.Human.Remind"
    assert last["afterReply"]["requests"] == []
    print("Both deadlines survived migration. Dropping the reminder failed on the second wake.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(work))
