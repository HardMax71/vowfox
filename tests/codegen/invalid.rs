// A bad message cannot cause an overdue timeout or mutate the saved store.
#[test]
fn invalid_inputs() {
    use crate::{
        app_orders_fulfillment as orders, app_project_allocation as budget,
        app_shop_returns as shop,
    };

    let mut empty = shop::Store::default();
    let amount = shop::Event::DeskOpen(0.into(), 50.into());
    assert_eq!(
        empty.post("bad", 0, 0.into(), Some(amount)),
        Err("InvalidInput")
    );
    assert_eq!(empty, shop::Store::default());

    let mut draft = budget::Store {
        state: budget::State::Draft(10.into(), 11.into()),
        ..budget::Store::default()
    };
    let publish = budget::Event::OwnerPublish;
    assert_eq!(
        draft.post("bad", 0, 0.into(), Some(publish)),
        Err("InvalidInput")
    );

    let mut cancelling = orders::Store {
        state: orders::State::Cancelling("A".into(), 4200.into(), 1.into()),
        ..orders::Store::default()
    };
    let old = cancelling.clone();
    let bad = orders::Event::DepotStopped("A/".into(), 1.into());
    assert_eq!(
        cancelling.post("bad", 0, 300001.into(), Some(bad)),
        Err("InvalidInput")
    );
    assert_eq!(cancelling, old);
}
