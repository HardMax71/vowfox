"""Call the public Python API with values outside the Fox domains."""
import unittest

import App_Orders_Fulfillment as orders
import App_Project_Allocation as budget
import App_Shop_Returns as shop


class InvalidInputs(unittest.TestCase):
    def test_bad_amount(self) -> None:
        for value in (0, 50001):
            with self.assertRaisesRegex(ValueError, "InvalidInput"):
                shop.post(shop.Store(), "bad", 0, 0, shop.DeskOpen(value, 50))

    def test_broken_invariant(self) -> None:
        with self.assertRaisesRegex(ValueError, "InvalidInput"):
            draft = budget.Store(budget.Draft(10, 11))
            budget.post(draft, "bad", 0, 0, budget.OwnerPublish())

    def test_bad_key_before_expiry(self) -> None:
        store = orders.Store(orders.Cancelling("A", 4200, 1))
        for key in ("", "A/", "Ї", "A "):
            with self.assertRaisesRegex(ValueError, "InvalidInput"):
                orders.post(store, "bad", 0, 300001, orders.DepotStopped(key, 1))


if __name__ == "__main__":
    unittest.main()
