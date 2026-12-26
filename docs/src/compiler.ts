export type Variant = HTMLElementTagNameMap["wa-badge"]["variant"]
export type Action = "check" | "preview"
interface Report { output: string, files: Record<string, string> }

export function withRefundBug(source: string) {
  return source.replace("when amount <", "when amount <=")
}

function reportLine(line: string) {
  const span = document.createElement("span")
  if (/^error\[|^ *\| *\^/.test(line)) span.className = "error"
  else if (/^inconclusive\[|^warning:|^partial  /.test(line)) span.className = "warning"
  else if (/^ *-->/.test(line)) span.className = "location"
  else if (/^ok  |^ *= help:/.test(line)) span.className = "success"
  span.textContent = line
  return span
}

export function renderReport(report: HTMLElement, output: string) {
  report.replaceChildren(...output.split(/(?<=\n)/).map(reportLine))
}

export async function compile(action: Action, name: string, source: string): Promise<Report & {status: string, variant: Variant}> {
  const start = performance.now()
  try {
    const response = await fetch("/api/compile", {
      method: "POST",
      credentials: "omit",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ action, source, name }),
      signal: AbortSignal.timeout(35000),
    })
    const { output, files } = await response.json() as Report
    const result = (status: string, variant: Variant) => ({ status, variant, output, files })
    if (response.status === 429 || response.status >= 500) return result("Unavailable", "warning")
    if (output.startsWith("inconclusive")) return result("Inconclusive", "warning")
    if (response.ok && /^warning:/m.test(output)) return result("Partial coverage", "warning")
    const elapsed = ((performance.now() - start) / 1000).toFixed(2)
    const outcome = action === "preview" ? "Recovered" : "Passed"
    return result((response.ok ? outcome : "Failed") + " in " + elapsed + "s", response.ok ? "success" : "danger")
  } catch {
    return {
      status: "Unavailable", variant: "danger", files: {},
      output: "Could not reach the compiler. Try again in a few seconds. Your edits are still here.",
    }
  }
}
