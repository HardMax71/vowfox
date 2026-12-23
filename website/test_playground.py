from unittest import TestCase

from werkzeug.exceptions import NotFound
from werkzeug.test import Client

from website.playground import ROOT
from website.playground import SLOTS
from website.playground import with_api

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

    def test_refund_walkthrough(self):
        response = self.client.post("/api/compile", json={"action": "check", "source": SOURCE})
        self.assertEqual(response.status_code, 200, response.json)
        self.assertIn("25/25 routes fully exact", response.json["output"])
        self.assertIn("Z3 checked 111 local formulas", response.json["output"])
        self.assertEqual(response.json["files"], {})
        broken = SOURCE.replace("amount < limit", "amount <= limit")
        for action in ("check", "preview"):
            with self.subTest(action=action):
                response = self.client.post("/api/compile", json={"action": action, "source": broken})
                self.assertEqual(response.status_code, 422, response.json)
                self.assertIn("line 16 contract RequireReview", response.json["output"])
                self.assertIn("counterexample", response.json["output"])
                self.assertEqual(response.json["files"], {})

    def test_timer_can_be_checked_but_cannot_be_generated(self):
        source = (ROOT / "examples/support.vow").read_text()
        check = self.client.post("/api/compile", json={"action": "check", "source": source})
        self.assertEqual(check.status_code, 200, check.json)
        preview = self.client.post("/api/compile", json={"action": "preview", "source": source})
        self.assertEqual(preview.status_code, 422, preview.json)
        self.assertIn("unsupported application target", preview.json["output"])
        self.assertEqual(preview.json["files"], {})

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
