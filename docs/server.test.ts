import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { test } from "node:test"
import { playground } from "./server.ts"

const app = playground()
const example = (name: string) => readFileSync(new URL("../examples/" + name + ".vow", import.meta.url), "utf8")
const refund = example("refund")
const send = (body: unknown, origin = "https://localhost", server = app) =>
  server.request("/api/compile", { method: "POST", headers: { "Content-Type": "application/json", origin },
    body: JSON.stringify(body) })
async function run(source: string, action = "check", status = 200) {
  const response = await send({ source, action })
  const result = await response.json() as { output: string, files: Record<string, string> }
  assert.equal(response.status, status, result.output)
  assert.equal(response.headers.get("cache-control"), "no-store")
  assert.equal(response.headers.get("x-content-type-options"), "nosniff")
  assert.ok(!result.output.includes("\x1b"))
  if (status !== 200 || action === "check") assert.deepEqual(result.files, {})
  return result
}

test("only same-origin requests, including the TLS proxy", async () => {
  for (const method of ["OPTIONS", "POST"]) {
    const res = await app.request("/api/compile", { method, headers: { origin: "https://example.org" } })
    assert.equal(res.status, 403)
    assert.equal(res.headers.has("access-control-allow-origin"), false)
  }
  for (const origin of ["http://localhost", "https://localhost"]) assert.equal((await send({}, origin)).status, 400)
  const res = await app.request("http://vowfox-site.fly.dev/api/compile", {
    method: "POST", headers: { origin: "https://vowfox-site.fly.dev", "content-type": "application/json" },
    body: JSON.stringify({ action: "check", source: refund }),
  })
  assert.equal(res.status, 200)
})

test("bounds, filenames, command allowlist and concurrency", async () => {
  for (const change of [{ action: "run" }, { name: "../x.vow" }, { source: "" }, { source: "\ud800" }])
    assert.equal((await send({ action: "check", source: refund, ...change })).status, 400)
  for (const source of ["é".repeat(16385), "x".repeat(100000)])
    assert.equal((await send({ action: "check", source })).status, 413)
  assert.equal((await send({ action: "check", source: refund }, "https://localhost", playground(0))).status, 429)
})

test("health and preview of ordinary, decimal and timed processes", async () => {
  assert.equal((await app.request("/api/health")).status, 200)
  for (const [file, name, tokens] of [
    ["refund", "Shop_Returns", ["namespace App_Shop_Returns"]],
    ["rates/before", "Shop_Pricing", ["decimal[0.01..999.99]", "Regular|Express"]],
    ["support", "Support_Triage", ["def runTimed"]],
  ] as const) {
    const result = await run(example(file), "preview")
    assert.match(result.output, /Source recovery passed/)
    const path = "App_" + name + ".lean"
    assert.deepEqual(Object.keys(result.files), [path])
    for (const token of tokens) assert.ok(result.files[path].includes(token))
  }
})

test("refund threshold and diagnostics", async () => {
  assert.equal((await run(refund)).output.trim(), "ok  example.vow  (25/25 routes fully covered, 1 example passed)")
  for (const action of ["check", "preview"]) {
    const { output } = await run(refund.replace("amount < limit", "amount <= limit"), action, 422)
    for (const text of ["error[contract]: rule violates `RequireReview`", "--> example.vow:16:7",
      "16 |       when amount <= limit", "expected: Review(amount =", "found: Requested, request Refunds.Pay(",
      "contract: example.vow:35"]) assert.ok(output.includes(text), output)
  }
  for (const [source, kind] of [[refund.replace("amount < limit", "amount : limit"), "syntax"],
    [example("rates/before").replaceAll("100.00", "100.0"), "input"]]) {
    const { output } = await run(source, "check", 422)
    assert.ok(output.startsWith("error[" + kind + "]") && output.includes("--> example.vow:"))
  }
})

test("coverage, partial processes and multi-file hints", async () => {
  assert.match((await run(refund.split("contracts complete")[0])).output, /partial  example.vow/)
  const preview = await run(example("credit"), "preview")
  assert.match(preview.output, /generate --allow-partial/)
  assert.match(preview.output, /1\/6 routes fully covered/)
  for (const file of ["shared", "dispatch/sale"]) assert.match((await run(example(file), "check", 422)).output, /vow check/)
})

for (const [name, before, after, reason] of [
  ["limit", "when amount < 5000", "when amount <= 5000", "amount = 5000"],
  ["handoff", "after 5min -> Queued emit Human.Assign", "after 5min -> Queued", "Human.Assign"],
  ["advanced/stripe", "-> Review emit Desk.Reconcile(session, amount)", "-> Shipping emit Stock.Ship(session)", "PaidAfterRelease"],
  ["advanced/twilio", "after 10min -> Investigating emit Desk.Investigate(message)",
    "after 10min -> EmailRequested emit Mail.SendDirections(message)", "MissingReceipt"],
  ["advanced/github", "-> Waiting(revision = event.revision)", "-> Approved(revision = event.revision)", "InvalidateBoth"],
  ["advanced/thumbnails", "matching position else -> reject OldJob",
    "require event.position <= state.position else -> reject OldJob", "SupersededJob"],
  ["replay/fulfillment", "emit Desk.Investigate(order, attempt)", "emit Payments.Refund(order, amount)", "Escalate"],
  ["replay/fulfillment", "matching order, attempt", "matching order", "StaleStop"],
]) test(name + " rejects " + reason, async () => {
  const source = example(name)
  assert.match((await run(source)).output, /^ok  /)
  if (name === "limit" || name === "handoff")
    assert.match((await run(source, "preview")).output, name === "limit" ? /3\/3/ : /13\/13/)
  const { output } = await run(source.replaceAll(before, after), "check", 422)
  assert.ok(output.includes(reason), output)
  if (reason === "StaleStop") assert.match(output, /rule violates `Cancellation`/)
  if (reason === "Escalate") assert.ok(output.includes("request Desk.Investigate") && output.includes("request Payments.Refund"))
})
