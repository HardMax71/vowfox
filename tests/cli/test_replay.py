"""Reproduce decisions from external event logs, including malformed inputs."""

from pathlib import Path

import pytest

LOGS = Path("examples/replay")


def replace(source, target, old, new):
    data = source.read_text()
    assert old in data
    target.write_text(data.replace(old, new))
    return target


def test_removed_shipment_is_observable(vow, tmp_path):
    paid = tmp_path / "paid.jsonl"
    paid.write_text((LOGS / "orders.jsonl").read_text().splitlines(keepends=True)[0])
    source = replace(LOGS / "orders.vow", tmp_path / "unshipped.vow", " emit Warehouse.Ship(order)", "")
    assert "ShipOnPayment" in vow("check", source, code=1)
    source.write_text(source.read_text().partition("contracts complete")[0])
    error = vow("replay", "--strict", source, LOGS / "orders.json", paid, code=1)
    assert "observed []" in error


def test_exclusion_blocks_strict_export(vow, tmp_path):
    mapping = replace(LOGS / "orders.json", tmp_path / "map.json", '"error"', '"exclude"')
    first, second = (LOGS / "orders.jsonl").read_text().splitlines(keepends=True)
    log = tmp_path / "log.jsonl"
    log.write_text(first + second.replace("paid", "unknown"))
    args = LOGS / "orders.vow", mapping, log
    assert "1 matched, 0 disagreed, 1 excluded" in vow("replay", *args)
    exports = tmp_path / "exports"
    error = vow("replay", "--strict", "--out", exports, *args, code=1)
    assert "replay excluded 1 case under --strict" in error
    assert not exports.exists()


def test_loans_without_ledger_observations(vow):
    report = vow("replay", LOGS / "loans.vow", LOGS / "loans.json", LOGS / "loans.jsonl", code=1)
    assert "2932 matched, 843 disagreed, 0 excluded" in report
    assert "no request list recorded for 11728 events in matching cases" in report


def test_ties_can_hide_earlier_disagreements(vow, tmp_path):
    source, log = LOGS / "invitations.vow", LOGS / "invitations.jsonl"
    report = vow("replay", source, LOGS / "invitations.json", log, code=1)
    assert "0 matched, 100 disagreed, 0 excluded" in report
    assert "100 × Started / Editor.Invite" in report
    mapping = replace(LOGS / "invitations.json", tmp_path / "map.json", '"ordered"', '"exclude"')
    excluded = vow("replay", "--strict", source, mapping, log, code=1)
    assert "0 matched, 2 disagreed, 98 excluded" in excluded
    assert "98 × excluded tied timestamps" in excluded


def test_prove_fulfillment_export_including_timer_before_late_stop(vow, tmp_path):
    report = vow("replay", "--strict", "--out", tmp_path, LOGS / "fulfillment.vow",
                 LOGS / "fulfillment.json", LOGS / "fulfillment.jsonl")
    assert "9 matched, 0 disagreed, 0 excluded, 2 duplicate" in report
    exported = tmp_path / "Orders_Fulfillment.replay.vow"
    assert "9 examples passed" in vow("prove", "--strict", exported)
    assert 'emit Desk.Investigate(order = "D", attempt = 1) then Refunding' in exported.read_text()


@pytest.mark.parametrize(("old", "new", "diagnostic"), [
    ('"Payments.Refund","fields":{"order":"B","amount":19.99',
     '"Payments.Refund","fields":{"order":"B","amount":10.00',
     'amount = 10.00)], observed [Payments.Refund(order = "B", amount = 19.99)]'),
    ('"outcome":"reject WrongAttempt"', '"outcome":"Refunding"',
     "Depot.Stopped, expected Refunding, observed reject WrongAttempt"),
    ('"outcome":"reject WrongAmount",', "", "missing outcome for refunded"),
])
def test_bad_fulfillment_event(vow, tmp_path, old, new, diagnostic):
    log = replace(LOGS / "fulfillment.jsonl", tmp_path / "log.jsonl", old, new)
    error = vow("replay", "--strict", LOGS / "fulfillment.vow", LOGS / "fulfillment.json", log, code=1)
    assert diagnostic in error


def test_missing_outcome_exclusion(vow, tmp_path):
    log = replace(LOGS / "fulfillment.jsonl", tmp_path / "log.jsonl", '"outcome":"reject WrongAmount",', "")
    mapping = replace(LOGS / "fulfillment.json", tmp_path / "map.json", '"missing": "error"', '"missing": "exclude"')
    error = vow("replay", "--strict", LOGS / "fulfillment.vow", mapping, log, code=1)
    assert "replay excluded 1 case under --strict" in error


def test_undo_retries_and_publication(vow, tmp_path):
    args = "examples/budget.vow", LOGS / "budget.json"
    report = vow("replay", "--strict", "--out", tmp_path, *args, LOGS / "budget.jsonl")
    assert "1 matched, 0 disagreed, 0 excluded, 1 duplicate" in report
    draft = tmp_path / "Project_Allocation.replay.vow"
    assert "at 4ms undo -> Draft(limit = 50, used = 20)" in draft.read_text()
    assert "at 7ms undo -> reject NothingToUndo" in draft.read_text()
    vow("check", "--strict", draft)
    bad = replace(LOGS / "budget.jsonl", tmp_path / "log.jsonl", '"units":20}}', '"units":25}}')
    assert "observed [Planning.Apply(units = 20)]" in vow("replay", "--strict", *args, bad, code=1)


def test_journal_repeated_id_is_a_new_submission(vow, tmp_path):
    args = LOGS / "printing.json", LOGS / "printing.jsonl"
    report = vow("replay", "--strict", "--out", tmp_path, "examples/printing.vow", *args)
    assert "1 matched, 0 disagreed, 0 excluded, 1 duplicate" in report
    book = tmp_path / "Print_Orders.replay.vow"
    assert "history Recorded1" in book.read_text()
    assert '"b" at 2 correct "a" by Press to 2 -> Printing(job = "J", total = 12, left = 10)' in book.read_text()
    assert '"b" at 2 correct "a" by Press to 2 -> reject Duplicate' in book.read_text()
    vow("check", "--strict", book)
    again = tmp_path / "again"
    vow("replay", "--strict", "--out", again, book, *args)
    assert "history Recorded2" in (again / book.name).read_text()


@pytest.mark.parametrize(("old", "new", "diagnostic"), [
    ('"revision":0,', "", "missing journal revision"),
    ('"id":"open",', "", "missing journal id"),
    ('"id":"open"', '"id":"bad id"', "invalid key in id"),
    ('"receipt":"a"', '"receipt":"bad id"', "invalid key in receipt"),
    ('"actor":"Press"', '"actor":"Other"', "unknown authority Other"),
    ('"atMs":5,"name":"fix","id":"b","revision":2', '"atMs":5,"name":"fix","id":"b","revision":4',
     "delivery ID reused"),
    ('"reject Duplicate"', '"Printing"', "expected Printing, observed reject Duplicate"),
    ('"name":"void","id":"v"', '"name":"void","id":"b"', "observed reject ConflictingId"),
])
def test_journal_diagnostics(vow, tmp_path, old, new, diagnostic):
    bad = replace(LOGS / "printing.jsonl", tmp_path / "log.jsonl", old, new)
    error = vow("replay", "examples/printing.vow", LOGS / "printing.json", bad, code=1)
    assert diagnostic in error
