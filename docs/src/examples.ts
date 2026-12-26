export const bugExamples = new Map([["refunds", "refund"], ["limit", "limit"]])

export function withRefundBug(source: string) {
  return source.replace("when amount <", "when amount <=")
}
