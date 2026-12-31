import { readFileSync } from "node:fs"
import type { APIRoute } from "astro"
import { getCollection } from "astro:content"

export const GET: APIRoute = async ({ site }) => {
  const guides = await getCollection("docs")
  const links = guides.sort((a, b) => a.id.localeCompare(b.id)).map(({ data, id }) =>
    `- [${data.title}](${new URL(id + ".md", site)})`)
  const limit = readFileSync("examples/limit.fox", "utf8")
  const source = limit.replace("when amount <", "when amount <=")
  const request = JSON.stringify({ action: "check", name: "limit.fox", source })
  return new Response(`# Vowfox

> Vowfox checks business rules before you ship them. You write the rule and the outcome you expect, and it finds an input where they disagree. It also finds inputs where two rules overlap.

Use it for approval limits, refunds, deadlines, retries, handoffs and duplicate events. Use vowfox pack and vowfox run to call the same Lean evaluator from any language. The bundle contains the full source. Use vowfox cases to test an existing service.

When changing an existing rule, preserve a separate approved revision and its imports. Compare typed executions from fresh with vowfox diff --exact and open cases with vowfox migrate --review. Keep the entire old edition if a case is missing, disagrees or remains unresolved. Check command help for check --against and migrate --review SNAPSHOT --against SOURCE in post-v0.5.0 builds. The host owns transaction isolation, atomic publication, clocks and external work.

## Try it with one call

A shop wants a person to review every refund of $50 or more. The rule below says \`amount <= 5000\` (in cents) where it needs \`<\`.

\`\`\`sh
curl -sS ${new URL("api/compile", site)} -H 'Content-Type: application/json' -d '${request}'
\`\`\`

The answer is HTTP 422, and \`output\` names the refund that skips the review.

\`\`\`text
= input: fresh + Desk.Request(amount = 5000)
= expected: Review, no requests
=    found: Auto, no requests
\`\`\`

A rule that passes gets a 200. A 429 means both compiler slots are busy, so try again in a few seconds. The playground takes one file of up to 32 KiB.

Send it sample data only. For private rules, [install Vowfox](${new URL("docs/verification.md#install-vowfox", site)}) and run \`./vowfox check FILE\` on your own machine. The [same guide](${new URL("docs/verification.md#use-a-coding-agent", site)}) covers the skill and the MCP server for coding agents.

In v0.5.0, inspect \`vowfox describe PLAN.turn\` before integrating. Check wireFormat (vowfox.jsonl/1) and protocol (ordinary, journal or flow). Use the executable directly. Start \`vowfox run --ready PLAN.turn\`, require the ready greeting and exchange one UTF-8 JSON object per line over stdin and stdout. Keep stderr separate. If the deployment requires proof replay, use \`vowfox run --ready --proof CERTIFICATE.lean PLAN.turn\` and require both ready and sourceCertified. Review every ordered request even on a refusal. Check the host integration against the protocol transcripts shipped with this build.

In v0.5.0, use \`vowfox ask --input probes.jsonl A.fox B.fox\` for questions about alternative checked rules. A diff probe supplies a request. Only confirmed complete replies count as observations. An ageRangeMs that straddles expiry yields no decision. Never infer approval or a delivery guarantee from these checks.

Compare two checked flows with \`vowfox diff --json OLD.fox NEW.fox\`. Read execution_trace from fresh. For a changed deadline inspect afterScheduling for the required wakes and ordered work. A bounded search miss leaves equivalence open. Add --exact for a finite closure check of all typed executions from fresh. The equivalent status covers that interface only. Review contract changes and older saved cases separately.

To resume a receipt journal, Vowfox v0.5.0 accepts scope (caseId and edition) with a committed history. Send the returned checkpoint instead of history on later calls, with the same trusted scope. The host protects integrity and freshness. For linked flows use populationId and edition in scope. Keep one checkpoint for the whole ordered roster and submit pendingWake at zero delay before any other input. Use unscoped full histories for ask.

## Guides

${links.join("\n")}
`)
}
