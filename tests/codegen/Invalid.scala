object Invalid {
  def main(args: Array[String]): Unit = {
    import App_Shop_Returns as shop
    import App_Project_Allocation as budget
    import App_Orders_Fulfillment as orders

    val amount = shop.Event.DeskOpen(0, 50)
    assert(shop.post(shop.Store(), "bad", 0, 0, Some(amount)) == Left("InvalidInput"))
    val draft = budget.Store(budget.State.Draft(10, 11))
    val publish = budget.Event.OwnerPublish
    assert(budget.post(draft, "bad", 0, 0, Some(publish)) == Left("InvalidInput"))
    val cancelling = orders.Store(orders.State.Cancelling("A", 4200, 1))
    val bad = orders.Event.DepotStopped("A/", 1)
    assert(orders.post(cancelling, "bad", 0, 300001, Some(bad)) == Left("InvalidInput"))
  }
}
