# Business examples

## Who answers when the AI goes quiet?

A support team gives an AI assistant five minutes to draft a reply. If it says it's unsure after ten seconds, there's no reason to wait another four minutes and fifty seconds. The ticket goes straight to a person.

[Try the short handoff rule](playground.md?example=handoff). An answer ends the wait. An uncertain reply or a timeout sends the ticket to the human queue.

```fox
  in Waiting {
    on AI.Answer -> Done
    on AI.Unsure -> Queued emit Human.Assign
    after 5min -> Queued emit Human.Assign
  }
```

Remove `emit Human.Assign` from the timeout and choose Check. The saved state still says `Queued`. The contract catches the missing assignment. Reset restores the rule.

[Follow a ticket through the human reply](playground.md?example=support). This longer example accepts a confident answer at exactly five minutes. A millisecond later the system assigns the ticket to a person first and refuses the late answer. The customer should get one reply.

The application has to wake the ticket when the wait expires. If nobody on the team answers, the ticket stays in the queue. Vowfox can check who gets the ticket and how many replies the process requests. It can't judge the answer itself.

What if a person already has the answer at minute four? In the first example the person has to wait. The [takeover rule](playground.md?example=intervention) lets them answer immediately. If the AI replies later, the ticket is already closed.

The team might try the AI again instead. With [one deadline for both attempts](playground.md?example=deadline), a retry at minute four gets one minute. The [three-attempt example](playground.md?example=retry) keeps track of which attempt each reply belongs to. An answer to the first request can't settle the third.

## Who gets the agent next?

Two customers ask for help. One AI agent can draft only one reply at a time. While the first draft is in progress, the service refuses the second request. Five minutes and one millisecond after the first draft starts, the service requests a human review. The agent can now take the second request if the caller tries again.

The [shared agent example](../../docs/verification.md#what-if-many-cases-share-an-agent) checks that the two drafts can't overlap and that this handoff can happen. You can ask the same questions about tickets 2 and 1,000,000. Run the example locally because it uses two files.

Who gets priority if three customers try again at once? The capacity rule leaves that open. To promise service in arrival order, the process needs to remember who is waiting. The [queue example](playground.md?example=queue) shows how to keep two entries in order within one case.

## Can we refund an order while the warehouse is packing it?

A customer cancels a $19.99 order. The warehouse may already have handed the parcel to a carrier. [Shopify’s fulfillment guide](https://help.shopify.com/en/manual/fulfillment/fulfilling-orders/app-fulfillment) explains why a merchant who asks a fulfillment service to cancel an accepted order needs to wait for its response.

Start with [one paid order](playground.md?example=orders). Remove `emit Warehouse.Ship(order)` and choose Check. The rule still saves `Requested`. The limit of one shipment still holds. The `ShipOnPayment` contract catches the missing request.

Now [try the cancellation process](playground.md?example=fulfillment). This shop allows a second attempt if the warehouse declines the first. Each attempt gets five minutes before a person investigates. The shop requests a full refund only when the warehouse or the reviewer confirms that the parcel stopped.

| What happened | What the shop does |
| --- | --- |
| The carrier took the parcel while cancellation was pending. | Mark it shipped. Leave the refund to a separate returns process. |
| Nobody replied for five minutes and one millisecond. | Ask a person to investigate. Keep the payment intact. |
| A reply to the first attempt arrives during the second. | Ignore the old reply. Keep the second deadline. |
| The warehouse confirms the stop while a person is investigating. | Close the review and request one refund. |
| The warehouse declines twice. | Wait for shipment. Refuse a third cancellation. |
| The bank reported $10 of the $19.99. | Keep the refund open until the bank confirms the full amount. |

Try replacing `emit Desk.Investigate(order, attempt)` with `emit Payments.Refund(order, amount)`. Choose Check. The `Escalate` contract shows how silence could trigger a refund for a parcel already on its way.

Reset the example. Under `on Depot.Stopped`, change `matching order, attempt` to `matching order`. Now a confirmation from the wrong attempt can trigger a refund. [Replay eight orders locally](../../docs/verification.md#replay-a-cancellation) to see which replies arrived late.

## Approvals and duplicate requests

A proposal needs two votes from a list of three people. The first vote records the voter and leaves the proposal open. If the first reviewer clicks twice, the proposal still has one vote. If they withdraw it, the count goes back to zero. [Try the approval rules](playground.md?example=approvals).

Two invoices can have the same amount. The [invoice example](playground.md?example=billing) checks the invoice ID. Two deliveries of the same invoice produce one entry. A second ID for the same amount gets its own entry. The example stores two IDs, so it refuses a third invoice. Try changing both `Ledger.Post(id, amount)` requests to `Ledger.Post(id = id, amount = 100)`. The sample bills both cost 100. The contracts also check the amount for every other price and catch the error.

Sometimes the ID alone isn't enough. An engineer updates a drawing while a supervisor still has the old revision open. Before [queuing the job](playground.md?example=manufacturing), the factory checks the revision as well as the drawing number.

## Which order of events counts?

The accounts team receives an invoice before the goods arrive. [Try the clearance process](playground.md?example=invoices). It holds the invoice until someone records the delivery. If the goods arrive first, the team waits for the invoice. Clearance requires both records.

A customer has two loan offers. [Try the offer process](playground.md?example=loans). This lender allows the customer to accept only the newer offer while both are open. If the lender cancels the newer offer first, the older offer becomes available again.

[Replay the sample logs](../../docs/verification.md#compare-a-policy-with-a-log) to see where each policy disagrees with recorded decisions. A disagreement is a reason to check the policy with the team. An invoice may have cleared early, or the log may be missing a delivery.

## Did the editor invite a second reviewer?

[This journal's rule](playground.md?example=invitations) allows the editor to send one invitation per paper. A second invitation gets refused. The rule passes every contract we wrote for it.

In the sample log, every paper has two entries for “invite reviewers”. A journal might invite several reviewers or replace one who declined. Before changing the rule, ask the editor which invitations count as a new request. An invitation ID would help distinguish a new invitation from a retry.

[Replay the invitation log](../../docs/verification.md#what-do-tied-timestamps-hide) to see how a filter can hide 98 of the 100 disagreements.

## Receipts and corrections

A shop owes a customer $24. The bank reports a payment of $12. The [bank transfer rule](playground.md?example=credit) requires one receipt for the approved account and the full $24. The claim stays open. The application must verify that the receipt came from the bank. This example deliberately leaves some cases open, such as a payment reported before approval. See [why the check reports partial coverage](../../docs/verification.md#what-does-partial-coverage-mean).

A printer accepts partial work. On an order of 12 copies, the press reports four copies and then three. Five remain. The operator [corrects the first report](playground.md?example=printing) to two copies. The second report still counts, so the press now owes seven.

In a draft budget, the team can [undo a reservation](playground.md?example=budget) until it publishes the plan. After publication another team has the plan, so undo is no longer available.
