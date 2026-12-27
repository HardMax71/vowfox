"""Call the public Python API with values a dynamic caller might pass."""
import unittest

import App_Help_Handoff as handoff
import App_Orders_Fulfillment as orders
import App_Project_Allocation as budget
import App_Shop_Returns as shop


class InvalidInputs(unittest.TestCase):
    def test_bad_amount(self) -> None:
        for value in (0, 50001, True, 50.0, "50"):
            with self.assertRaisesRegex(ValueError, "InvalidInput"):
                shop.post(shop.Store(), "bad", 0, 0, shop.DeskOpen(value, 50))

    def test_bad_delivery(self) -> None:
        for error, message_id, revision, now_ms in (
            ("InvalidInput", 1, 0, 0),
            ("InvalidInput", ["bad"], 0, 0),
            ("StaleRevision", "bad", False, 0),
            ("StaleRevision", "bad", 0.0, 0),
            ("StaleTime", "bad", 0, True),
            ("StaleTime", "bad", 0, 0.5),
        ):
            with self.assertRaisesRegex(ValueError, error):
                shop.post(shop.Store(), message_id, revision, now_ms, None)

    def test_broken_invariant(self) -> None:
        with self.assertRaisesRegex(ValueError, "InvalidInput"):
            draft = budget.Store(budget.Draft(10, 11))
            budget.post(draft, "bad", 0, 0, budget.OwnerPublish())

    def test_bad_key_before_expiry(self) -> None:
        store = orders.Store(orders.Cancelling("A", 4200, 1))
        for key in ("", "A/", "Ї", "A "):
            with self.assertRaisesRegex(ValueError, "InvalidInput"):
                orders.post(store, "bad", 0, 300001, orders.DepotStopped(key, 1))

    def test_event_type(self) -> None:
        store = handoff.Store(handoff.Waiting())
        for event in ("after", handoff.HumanAssign(), handoff.Waiting()):
            with self.assertRaisesRegex(ValueError, "InvalidInput"):
                handoff.post(store, "bad", 0, 300001, event)


if __name__ == "__main__":
    unittest.main()
