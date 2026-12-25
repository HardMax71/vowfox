from unittest import TestCase

from werkzeug.exceptions import NotFound
from werkzeug.test import Client

from docs.playground import ROOT
from docs.playground import SLOTS
from docs.playground import with_api

SOURCE = (ROOT / "examples/refund.vow").read_text()


class PlaygroundTest(TestCase):
    def setUp(self):
        self.client = Client(with_api(NotFound()))

    def test_foreign_origins_cannot_start_a_check(self):
        for method in ("OPTIONS", "POST"):
            with self.subTest(method=method):
                response = self.client.open(
                    "/api/compile", method=method, headers={"Origin": "https://example.org"},
                    json={"action": "check", "source": SOURCE},
                )
                self.assertEqual(response.status_code, 403)
                self.assertNotIn("Access-Control-Allow-Origin", response.headers)

    def test_same_origin_and_fly_behind_https_proxy(self):
        for origin in ("http://localhost", "https://localhost"):
            with self.subTest(origin=origin):
                response = self.client.post("/api/compile", headers={"Origin": origin}, json={})
                self.assertEqual(response.status_code, 400)
                self.assertNotIn("Access-Control-Allow-Origin", response.headers)

    def test_preview_uses_the_packaged_compiler(self):
        self.assertEqual(self.client.get("/api/health").status_code, 200)
        response = self.client.post(
            "/api/compile", base_url="http://vowfox-site.fly.dev",
            headers={"Origin": "https://vowfox-site.fly.dev"},
            json={"action": "preview", "source": SOURCE},
        )
        self.assertEqual(response.status_code, 200, response.json)
        self.assertIn("Source recovery passed", response.json["output"])
        self.assertEqual(list(response.json["files"]), ["App_Shop_Returns.lean"])
        self.assertIn("namespace App_Shop_Returns", response.json["files"]["App_Shop_Returns.lean"])

    def test_first_examples_and_incomplete_rules(self):
        for name, old, new, result, failure in (
            ("limit", "when amount < 5000", "when amount <= 5000", "3/3", "amount = 5000"),
            ("handoff", "after 5min -> Queued emit Human.Assign", "after 5min -> Queued", "13/13", "Human.Assign"),
        ):
            with self.subTest(name=name):
                src = (ROOT / f"examples/{name}.vow").read_text()
                for action in ("check", "preview"):
                    r = self.client.post("/api/compile", json={"action": action, "source": src})
                    self.assertEqual(r.status_code, 200, r.json)
                    self.assertIn(result, r.json["output"])
                r = self.client.post("/api/compile", json={"action": "check", "source": src.replace(old, new)})
                self.assertEqual(r.status_code, 422, r.json)
                self.assertIn(failure, r.json["output"])
        r = self.client.post("/api/compile", json={"action": "check", "source": SOURCE.split("contracts complete")[0]})
        self.assertIn("partial  example.vow", r.json["output"])
        r = self.client.post("/api/compile", json={
            "action": "preview", "source": (ROOT / "examples/credit.vow").read_text(),
        })
        self.assertIn("generate --allow-partial", r.json["output"])
        self.assertIn("1/6 routes fully covered", r.json["output"])

    def test_cancellation_requires_confirmation_before_refund(self):
        src = (ROOT / "examples/replay/fulfillment.vow").read_text()
        r = self.client.post("/api/compile", json={"action": "check", "source": src})
        self.assertEqual(r.status_code, 200, r.json)
        self.assertIn("57/57", r.json["output"])
        early = src.replace("emit Desk.Investigate(order, attempt)", "emit Payments.Refund(order, amount)")
        r = self.client.post("/api/compile", json={"action": "check", "source": early})
        self.assertEqual(r.status_code, 422, r.json)
        self.assertIn("rule violates `Escalate`", r.json["output"])
        self.assertIn("request Desk.Investigate", r.json["output"])
        self.assertIn("request Payments.Refund", r.json["output"])
        stale = src.replace("matching order, attempt", "matching order")
        r = self.client.post("/api/compile", json={"action": "check", "source": stale})
        self.assertEqual(r.status_code, 422, r.json)
        self.assertIn("rule violates `StaleStop`", r.json["output"])
        self.assertIn("rule violates `Cancellation`", r.json["output"])

    def test_advanced_examples_reject_incorrect_decisions(self):
        cases = (
            ("stripe", "-> Review emit Desk.Reconcile(session, amount)",
             "-> Shipping emit Stock.Ship(session)", "PaidAfterRelease"),
            ("twilio", "after 10min -> Investigating emit Desk.Investigate(message)",
             "after 10min -> EmailRequested emit Mail.SendDirections(message)", "MissingReceipt"),
            ("github", "-> Waiting(revision = event.revision)",
             "-> Approved(revision = event.revision)", "InvalidateBoth"),
            ("thumbnails", "matching position else -> reject OldJob",
             "require event.position <= state.position else -> reject OldJob", "SupersededJob"),
        )
        for name, original, broken, contract in cases:
            with self.subTest(name=name):
                source = (ROOT / f"examples/advanced/{name}.vow").read_text()
                self.assertEqual(source.count(original), 1)
                response = self.client.post("/api/compile", json={"action": "check", "source": source})
                self.assertEqual(response.status_code, 200, response.json)
                self.assertTrue(response.json["output"].startswith("ok  "), response.json)
                response = self.client.post("/api/compile", json={
                    "action": "check", "source": source.replace(original, broken),
                })
                self.assertEqual(response.status_code, 422, response.json)
                self.assertIn(f"rule violates `{contract}`", response.json["output"])

    def test_multi_file_hint(self):
        for path in ("shared.vow", "dispatch/sale.vow"):
            with self.subTest(path=path):
                src = (ROOT / "examples" / path).read_text()
                r = self.client.post("/api/compile", json={"action": "check", "source": src})
                self.assertEqual(r.status_code, 422, r.json)
                self.assertIn("./vow check", r.json["output"])

    def test_refund_walkthrough(self):
        response = self.client.post("/api/compile", json={"action": "check", "source": SOURCE})
        self.assertEqual(response.status_code, 200, response.json)
        self.assertEqual(
            response.json["output"].strip(),
            "ok  example.vow  (25/25 routes fully covered, 1 example passed)",
        )
        self.assertEqual(response.json["files"], {})
        broken = SOURCE.replace("amount < limit", "amount <= limit")
        for action in ("check", "preview"):
            with self.subTest(action=action):
                response = self.client.post("/api/compile", json={"action": action, "source": broken})
                self.assertEqual(response.status_code, 422, response.json)
                output = response.json["output"]
                self.assertTrue(output.startswith("error[contract]: rule violates `RequireReview`"))
                self.assertIn("--> example.vow:16:7", output)
                self.assertIn("16 |       when amount <= limit", output)
                self.assertIn("expected: Review(amount =", output)
                self.assertIn("found: Requested, request Refunds.Pay(", output)
                self.assertIn("contract: example.vow:35", output)
                self.assertEqual(response.json["files"], {})

    def test_pricing_preview_preserves_scale_and_choices(self):
        source = (ROOT / "examples/rates/before.vow").read_text()
        response = self.client.post("/api/compile", json={"action": "preview", "source": source})
        self.assertEqual(response.status_code, 200, response.json)
        app = response.json["files"]["App_Shop_Pricing.lean"]
        self.assertIn("decimal[0.01..999.99]", app)
        self.assertIn("Regular|Express", app)

    def test_syntax_error_and_decimal_scale(self):
        for source, expected in [
            (SOURCE.replace("amount < limit", "amount : limit"), "error[syntax]"),
            ((ROOT / "examples/rates/before.vow").read_text().replace("100.00", "100.0"), "error[input]"),
        ]:
            with self.subTest(expected=expected):
                response = self.client.post("/api/compile", json={"action": "check", "source": source})
                self.assertEqual(response.status_code, 422, response.json)
                self.assertTrue(response.json["output"].startswith(expected))
                self.assertIn("--> example.vow:", response.json["output"])
                self.assertNotIn("\x1b", response.json["output"])

    def test_preview_includes_timed_entry_point(self):
        source = (ROOT / "examples/support.vow").read_text()
        check = self.client.post("/api/compile", json={"action": "check", "source": source})
        self.assertEqual(check.status_code, 200, check.json)
        preview = self.client.post("/api/compile", json={"action": "preview", "source": source})
        self.assertEqual(preview.status_code, 200, preview.json)
        self.assertIn("def runTimed", preview.json["files"]["App_Support_Triage.lean"])

    def test_bounds_and_command_allowlist(self):
        for change, expected in [
            ({"source": ""}, 400),
            ({"action": "run"}, 400),
            ({"name": "../x.vow"}, 400),
            ({"source": "a" * 32769}, 413),
            ({"source": "a" * 100000}, 413),
        ]:
            with self.subTest(expected=expected):
                body = {"action": "check", "source": SOURCE, **change}
                self.assertEqual(self.client.post("/api/compile", json=body).status_code, expected)

    def test_busy_server_does_not_queue_another_process(self):
        with SLOTS, SLOTS:
            response = self.client.post("/api/compile", json={"action": "check", "source": SOURCE})
            self.assertEqual(response.status_code, 429)
