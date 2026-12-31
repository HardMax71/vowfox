"""Cross-check integer partitions against packed executions and saved populations."""
import json
from pathlib import Path
import tempfile

from checkpoints import call, run
from comparison import compare, witness
from review import population, case, review
from timed import pack, replay, row

refund = Path("docs/examples/limit.fox")
allowance = Path("scientific-guide/uncertainty/guards/allowance.fox")


def stats(result, total, kept, linked=False):
    check, = result["checks"]
    assert check["method"] == ("linked decision agreement" if linked else "symbolic guards")
    assert (check["booleanCells"], check["cells"], check["excludedCells"]) == (total, kept, total-kept)
    assert (check["atomLimit"], check["cellLimit"]) == (32, 1024)
    assert result["contractsCompared"] is False
    return check


def rounded_totals(tmp):
    source = Path("docs/examples/fees.fox").read_text().split("example RoundedDown")[0]

    def policy(name, op, num):
        text = source.replace("round_down(amount * 3 / 100)", f"{op}({num})")
        text = text.replace("round_down(event.amount * 3 / 100)",
                            f"{op}({num.replace('amount', 'event.amount')})")
        file = tmp / f"fee-{name}.fox"
        file.write_text(text)
        return file

    rows = [dict(state="fresh", event=dict(port="Checkout.Charge", fields=dict(amount=amount)))
            for amount in ("0.00", "0.01", "0.33", "0.50", "2.50", "99.99", "999.99")]
    ties = []
    for mode in ("round_down", "round_up", "round_half_up"):
        a = policy("simple", mode, "amount * 3 / 100")
        b = policy("sum", mode, "(amount * 4 + amount * 2) / 200")
        result = compare(a, b, 0, exact=True)
        assert result["method"] == "symbolic guards"
        expected = run(pack(tmp, "simple", a), *rows)
        assert run(pack(tmp, "sum", b), *rows) == expected
        ties.append(expected[3]["requests"][0]["fields"]["fee"])
        c = policy("whole", mode, "(amount + amount) / 2")
        d = tmp / "fee-identity.fox"
        d.write_text(source.replace("round_down(amount * 3 / 100)", "amount")
                     .replace("round_down(event.amount * 3 / 100)", "event.amount"))
        compare(c, d, 0, exact=True)
    assert ties == ["0.01", "0.02", "0.02"]
    lower = policy("lower", "round_down", "amount * 3 / 100")
    compare(lower, b, 1, exact=True)
    print("All three rounding modes preserve a common ratio. A half-cent tie separates the modes.")


def refunds(tmp):
    source = refund.read_text()
    candidate = tmp / "refund.fox"
    for guard, total, kept in [
        ("amount < 4999 or amount == 4999", 8, 3),
        ("amount >= 1 and amount < 5000", 4, 2),
        ("amount <= 4999 and amount != 5000", 4, 3),
        ("5001 > 1 + amount", 4, 2),
        ("amount + 73 < 5073", 4, 2),
        (" or ".join(f"amount < {n*250}" for n in range(1,21)), 2**20, 21),
    ]:
        candidate.write_text(source.replace("when amount < 5000", "when "+guard))
        stats(compare(refund, candidate, 0, exact=True), total, kept)
    # A real difference one unit wide. Neither literal in the guards
    # supplies the separating input directly.
    shifted = []
    for threshold in (5000, 5001):
        p = tmp / f"shifted{threshold}.fox"
        p.write_text(source.replace("when amount < 5000", f"when amount + 73 < {threshold+73}")
                     .replace("event.amount < 5000", f"event.amount < {threshold}")
                     .replace("event.amount >= 5000", f"event.amount >= {threshold}"))
        shifted.append(p)
    step, = witness(*shifted, "record", exact=True)["steps"]
    assert step["event"]["fields"] == {"amount": 5000}
    assert [step[side+"Reply"]["state"] for side in ("before", "after")] == ["Review","Auto"]
    print("Twenty thresholds use 21 rows. A one-unit change replays at the shifted cut.")


def policies(tmp, timed=False):
    text = allowance.read_text()
    if timed:
        text = text.replace("1..50000", "1..12").replace(
            "  in Open(ceiling) {", "  in Open(ceiling) {\n    after 1min -> Done emit Treasury.Refer")
        text += "contract Lapse { in Open after 1min must commit Done requests exactly [Treasury.Refer] }\n"
    same = text.replace("when amount < ceiling", "when amount <= ceiling and ceiling != amount")
    same = same.replace("-> Open(ceiling)", "-> Open(ceiling = ceiling + 0)").replace(
        "emit Treasury.Pay(amount)", "emit Treasury.Pay(amount = amount * 3 - amount * 2)")
    different = (text.replace("amount < ceiling", "amount <= ceiling")
                 .replace("event.amount < state", "event.amount <= state")
                 .replace("event.amount >= state", "event.amount > state"))
    paths = []
    for label, body in zip(("original","rewrite","changed"), (text, same, different), strict=True):
        folder = tmp / label
        folder.mkdir(parents=True)
        src = folder / "account.fox"
        src.write_text(body)
        if timed:
            src = folder / "flow.fox"
            src.write_text("""flow Benefit {
  use Benefits.Allowance as Account finish Done
  accept Account.Desk.SetLimit
  accept Account.Desk.Claim
  check possible(finished)
}
""")
        call("check", "--strict", src)
        paths.append(src)
    return paths


def accounts(tmp):
    a,b,c = policies(tmp / "accounts")
    check = stats(compare(a,b,0,exact=True), 9, 4)
    assert check["outputCells"] == 2
    extra = tmp / "correlated.fox"
    extra.write_text(a.read_text().replace("when amount < ceiling",
        "when amount < ceiling and not (amount >= 40000 and ceiling <= 20000)"))
    joint = stats(compare(a,extra,0,exact=True), 8, 7)
    roots = population([case(str(n), "Open", ceiling=n) for n in (1,12737,50000)])
    assert review(a,extra,roots)["checks"] == [joint]*3
    # This time the exception contains exactly one point. The ceiling
    # comes from a *previous* call and need not be a public literal there.
    corner = tmp / "corner.fox"
    exception = "(event.amount >= 19999 and state.ceiling <= 20000)"
    corner.write_text(extra.read_text().replace("40000", "19999")
        .replace("when event.amount < state.ceiling", f"when event.amount < state.ceiling and not {exception}")
        .replace("when event.amount >= state.ceiling", f"when event.amount >= state.ceiling or {exception}"))
    first, second = witness(a,corner,"work",exact=True)["steps"]
    assert first["event"]["fields"] == {"ceiling":20000}
    assert second["event"]["fields"] == {"amount":19999}
    ok = review(a,b,roots)
    assert ok["checks"] == [check]*3
    assert ok["replacement"]["rows"] == roots["current"]["rows"]
    trace = witness(a,c,"work",exact=True)
    opened, claim = trace["steps"]
    assert opened["event"]["fields"]["ceiling"] == claim["event"]["fields"]["amount"]
    raw = population([case("E", "Open", ceiling=12737), case("F","Done")])
    loss = review(a,c,raw,1)
    assert loss["rootCaseId"] == "E"
    step, = loss["witness"]["steps"]
    assert step["event"]["fields"]["amount"] == 12737
    for side, src in (("before",a),("after",c)):
        reply, = run(pack(tmp,side,src),step[side+"Request"])
        assert reply == step[side+"Reply"]
    print("Saved ceilings agree under the rewrite. Paying at equality withholds the entire proposal.")


def tied_payments(tmp):
    # The two expressions agree just on the diagonal. Both versions
    # accept the same claims, even in the counterexample below.
    def policy(name, op, value):
        body = allowance.read_text().replace("amount < ceiling", f"amount {op} ceiling")
        body = body.replace("event.amount < state", f"event.amount {op} state")
        if op == "==":
            body = body.replace("event.amount >= state", "event.amount != state")
        if value == "ceiling":
            body = body.replace("emit Treasury.Pay(amount)", "emit Treasury.Pay(amount = ceiling)")
            body = body.replace("Pay(amount = event.amount)", "Pay(amount = state.ceiling)")
        src = tmp / f"{name}.fox"
        src.write_text(body)
        call("check", "--strict", src)
        return src

    raw = population([case("A", "Open", ceiling=2), case("B", "Open", ceiling=42999)])
    a = policy("tie", "==", "amount")
    b = policy("rewrite", "==", "ceiling")
    check, = compare(a,b,0,exact=True)["checks"]
    assert check["outputCells"] == 1
    assert review(a,b,raw)["checks"] == [check]*2
    c = policy("below", "<", "amount")
    d = policy("overpay", "<", "ceiling")
    witness(c,d,"work",exact=True)
    loss = review(c,d,raw,1)
    assert loss["rootCaseId"] == "A"
    step, = loss["witness"]["steps"]
    assert step["event"]["fields"] == {"amount": 1}
    for n,(side,src) in enumerate((("before",c),("after",d)),1):
        reply, = run(pack(tmp,side,src),step[side+"Request"])
        assert reply == step[side+"Reply"]
        assert reply["requests"] == [dict(port="Treasury.Pay",fields=dict(amount=n))]
    print("Substituting the ceiling works at equality. Below it a one-unit overpayment replays.")


def clocks(tmp):
    a,b,c = policies(tmp / "timed",True)
    check = stats(compare(a,b,0,exact=True), 9, 4, True)
    assert check["outputCells"] == 2
    plans = [pack(tmp,f"linked{i}",src) for i,src in enumerate((a,b,c))]
    scope = dict(populationId="benefits",edition="1")
    opened = row(1,dict(port="Account.Desk.SetLimit",fields=dict(ceiling=7)))
    saved, = run(plans[0],dict(opened,scope=scope,cases=1,history=[]))
    raw = dict(population([dict(caseId="E",revision=1)],checkpoint=saved["checkpoint"]),
               populationId="benefits")
    approved = review(a,b,raw)
    assert approved["checks"] == [check]
    probes = [row(1,dict(port="Account.Desk.Claim",fields=dict(amount=n)),60000) for n in range(1,13)]
    probes.append(row(1,"Account.wake",60001))
    results = []
    for plan, batch in zip(plans[:2], (raw["current"],approved["replacement"]), strict=True):
        owner = dict(scope,edition=str(batch["edition"]))
        replies = run(plan, *(dict(x,cases=1,scope=owner,checkpoint=batch["checkpoint"]) for x in probes))
        for r in replies:
            r.pop("checkpoint")
        results.append(replies)
    assert results[0] == results[1]
    assert [r["requests"][0]["port"] for r in results[0]] == (
        ["Account.Treasury.Pay"]*6 + ["Account.Treasury.Refer"]*7)
    loss = review(a,c,raw,1)
    assert "checkpoint" not in json.dumps(loss)
    step, = loss["witness"]["steps"]
    assert step["event"]["fields"] == {"amount":7}
    for plan, side in [(plans[0],"before"),(plans[2],"after")]:
        replay(plan,[opened],step,side)
    print("The last on-time millisecond and expiry agree. Saved linked difference replays at seven.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        rounded_totals(root)
        refunds(root)
        accounts(root)
        tied_payments(root)
        clocks(root)
