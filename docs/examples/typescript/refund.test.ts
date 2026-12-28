import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { test } from "node:test"
import { handle, type Action, type Claim } from "./refund.ts"

type Fields = Record<string, number>
type Step = {
  request: { state: string; fields: Fields; event: { port: string; fields: Fields } }
  expect:
    | { decision: "invalid" }
    | { decision: "commit" | "reject"; state: string; fields: Fields; requests: { fields: Fields }[]; reason?: string }
}

const claims: Record<string, (fields: Fields) => Claim> = {
  fresh: () => ({ status: "new" }),
  Pending: ({ amount, limit }) => ({ status: "pending", amount, limit }),
  Review: ({ amount }) => ({ status: "review", amount }),
  Requested: () => ({ status: "paid" }),
  Declined: () => ({ status: "declined" }),
}

const actions: Record<string, (fields: Fields) => Action> = {
  "Desk.Open": ({ amount, limit }) => ({ type: "open", amount, limit }),
  "Inspector.Passed": () => ({ type: "pass" }),
  "Inspector.Failed": () => ({ type: "fail" }),
  "Manager.Approve": () => ({ type: "approve" }),
  "Manager.Refuse": () => ({ type: "refuse" }),
}

const file = readFileSync(new URL("refund.cases.json", import.meta.url), "utf8")
const { cases }: { cases: { name: string; steps: Step[] }[] } = JSON.parse(file)

for (const { name, steps } of cases)
  test(name, () => {
    for (const { request, expect } of steps) {
      const claim = claims[request.state](request.fields)
      const action = actions[request.event.port](request.event.fields)
      if (expect.decision === "invalid") {
        assert.throws(() => handle(claim, action), RangeError)
        continue
      }
      const outcome = handle(claim, action)
      assert.deepEqual(outcome.claim, claims[expect.state](expect.fields))
      const payments = expect.requests.map(({ fields }) => fields.amount)
      assert.deepEqual(outcome.payments, payments)
      assert.equal(outcome.refused, expect.reason)
    }
  })
