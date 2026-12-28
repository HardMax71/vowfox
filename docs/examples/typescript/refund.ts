export type Claim =
  | { status: "new" }
  | { status: "pending"; amount: number; limit: number }
  | { status: "review"; amount: number }
  | { status: "paid" }
  | { status: "declined" }

export type Action =
  | { type: "open"; amount: number; limit: number }
  | { type: "pass" | "fail" | "approve" | "refuse" }

export type Outcome = { claim: Claim; payments: number[]; refused?: "OutOfOrder" }

function checkCents(cents: number) {
  if (!Number.isInteger(cents) || cents < 1 || cents > 50_000)
    throw new RangeError(`${cents} cents is outside 1 to 50000`)
}

function checkAmounts(record: Claim | Action) {
  if ("amount" in record) checkCents(record.amount)
  if ("limit" in record) checkCents(record.limit)
}

export function handle(claim: Claim, action: Action): Outcome {
  checkAmounts(claim)
  checkAmounts(action)
  if (claim.status === "new" && action.type === "open")
    return { claim: { status: "pending", amount: action.amount, limit: action.limit }, payments: [] }
  if (claim.status === "pending" && action.type === "pass") {
    if (claim.amount < claim.limit) return { claim: { status: "paid" }, payments: [claim.amount] }
    return { claim: { status: "review", amount: claim.amount }, payments: [] }
  }
  if (claim.status === "pending" && action.type === "fail")
    return { claim: { status: "declined" }, payments: [] }
  if (claim.status === "review" && action.type === "approve")
    return { claim: { status: "paid" }, payments: [claim.amount] }
  if (claim.status === "review" && action.type === "refuse")
    return { claim: { status: "declined" }, payments: [] }
  return { claim, payments: [], refused: "OutOfOrder" }
}
