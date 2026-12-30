"""From the repository root run python3 scientific-guide/uncertainty/editions/windows.py."""
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

cli = Path(".lake/build/bin/vowfox").resolve()
upgrade = Path.cwd() / "docs/examples/upgrade"
before, mapping, after = [upgrade / f"{name}.fox" for name in ("before","map","after")]
windows = Path(__file__).with_name("windows.fox")


def invoke(*args, expected=0, lines=None):
    raw = None if lines is None else "".join(json.dumps(q) + "\n" for q in lines)
    p = subprocess.run([cli,*args,"--json"], text=True, capture_output=True, input=raw,
                       timeout=90)
    assert p.returncode == expected, (args,p.returncode,p.stdout,p.stderr)
    return [json.loads(row) for row in p.stdout.splitlines()]


def event(name,job):
    return {"port":name,"fields":{"job":job}}


def request(state,age,e):
    fields = {"job":"A"} if state in ("Waiting","Submitted","Extended") else {}
    return {"state":state,"fields":fields,"ageMs":age,"event":e}


def expected(q,delay):
    # Independent reference, including chronological order and duplicate
    # appearances of work in individual answers and the aggregate reply.
    state = q["state"]
    fields = q["fields"]
    age = q["ageMs"]
    message = q["event"]
    answers = []

    def commit(target,data,work):
        nonlocal state,fields,age
        if target != state:
            age = 0
        state,fields = target,data
        answers.append({"decision":"commit","state":state,"fields":fields,"requests":work})

    def reject(reason):
        answers.append({"decision":"reject","reason":reason})

    limits = {"Submitted":delay,"Extended":360000}
    if state in limits and age > limits[state]:
        commit("Closed",{},[event("Queue.Cancel",fields["job"])])
    if message != "wake":
        tag = message["port"]
        job = message["fields"]["job"]
        if state == "fresh" and tag in ("Desk.Start","Desk.StartSix"):
            commit("Submitted" if tag == "Desk.Start" else "Extended",
                   {"job":job},[event("Queue.Send",job)])
        elif state in limits and tag == "Agent.Done":
            if job == fields["job"]:
                commit("Closed",{},[])
            else:
                reject("OldAttempt")
        else:
            reject("OutOfOrder")
    last = answers[-1] if answers else {"decision":"idle"}
    return {**last,"state":state,"fields":fields,"ageMs":age,"stack":[],
            "answers":answers,"requests":[w for a in answers for w in a.get("requests",[])],
            "wakeInMs":limits[state]+1-age if state in limits else None}


def canonical(data):
    return json.dumps(data,sort_keys=True)


def decisions(path,qs,delay,old=False):
    adapted = [dict(q,state="Waiting") if old and q["state"]=="Submitted" else q for q in qs]
    rows = invoke("decide",path,"--batch","--input","-",lines=adapted)
    replies = []
    for q,row in zip(qs,rows,strict=True):
        assert row["exitCode"] == 0 and not row["diagnostics"], row
        reply = {k:v for k,v in row.items() if k not in
                 ("command","diagnostics","exitCode","file","inputLine","status")}
        for item in [reply,*reply["answers"]]:
            if old and item.get("state")=="Waiting":
                item["state"]="Submitted"
        assert canonical(reply) == canonical(expected(q,delay)), (path,q,reply,expected(q,delay))
        replies.append(reply)
    return replies


def main():
    report, = invoke("check","--strict",windows)
    assert report["coverage"]["total"] == report["coverage"]["covered"] == 14
    assert report["examples"] == 2 and not report["certified"]
    print("windows.fox strict 14/14 routes, 2 examples,",report["formulas"],"formulas, no certificate")
    with tempfile.TemporaryDirectory() as d:
        retimed = Path(d)/"retimed.fox"
        src = after.read_text()
        assert src.count("after 5min")==2
        retimed.write_text(src.replace("after 5min","after 6min"))
        for target,code in [(after,0),(retimed,3),(windows,3)]:
            row, = invoke("migrate",before,mapping,target,expected=code)
            if code:
                assert "unsupported migration" in row["diagnostics"][0]["message"]
            print("migrate",target.name,"exit",code, row["status"])

        ages = [0,240000,299999,300000,300001,359999,360000,360001,10000000]
        legacy = ["wake",*[event(t,j) for t in ("Desk.Start","Agent.Done") for j in ("A","B")]]
        new = [event("Desk.StartSix",j) for j in ("A","B")]
        states = ["fresh","Submitted","Closed"]
        qs = [request(*x) for x in itertools.product(states,ages,legacy)]
        more = [request(*x) for x in itertools.product(states,ages,new)]
        more += [request(*x) for x in itertools.product(["Extended"],ages,legacy+new)]
        old = decisions(before,qs,300000,old=True)
        same = decisions(after,qs,300000)
        reset = decisions(retimed,qs,360000)
        combined = decisions(windows,qs+more,300000)
        assert old == same == combined[:len(qs)]
        print("Independent reference matched",3*len(qs)+len(combined),"decisions across four sources")
        print("Old requests",len(qs),"rename disagreements 0, combined disagreements 0")
        print("Additional decisions under the combined policy",len(more))
        print("Retime disagreements",sum(a!=b for a,b in zip(old,reset,strict=True)))
        for age,e in [(240000,"wake"),(300000,"wake"),(300001,event("Agent.Done","A"))]:
            i = qs.index(request("Submitted",age,e))
            print("age",age,"event","wake" if e=="wake" else "Agent.Done")
            for name,r in [("preserved",old[i]),("retimed",reset[i])]:
                print(" ",name,r["decision"],r["state"],"wakeInMs",r["wakeInMs"],
                      "answers",[a["decision"] for a in r["answers"]],
                      "work",[w["port"] for w in r["requests"]])


if __name__ == "__main__":
    main()
