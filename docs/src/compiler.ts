import type { Diagnostic } from "@codemirror/lint"
import type { Text } from "@codemirror/state"

type Variant = "success" | "warning" | "danger"
export type Action = "check" | "preview"
interface Report { output: string, files: Record<string, string> }
export type Result = Report & { status: string, variant: Variant }
const styles = [
  ["error", /^error\[|^ *\| *\^/],
  ["warning", /^inconclusive\[|^warning:|^partial  /],
  ["location", /^ *-->/],
  ["success", /^ok  |^ *= help:/],
] as const

export function reportLines(output: string) {
  return output.split(/(?<=\n)/).map(text => ({ text, style: styles.find(([, pattern]) => pattern.test(text))?.[0] }))
}

export async function compile(action: Action, name: string, source: string): Promise<Result> {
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

export function diagnostics(doc: Text, output: string) {
  return output.split(/\n\n(?=error\[|inconclusive\[)/)
    .map(message => diagnostic(doc, message)).filter(issue => issue !== undefined)
}

function diagnostic(doc: Text, message: string): Diagnostic | undefined {
  const match = message.match(/^ *--> .+?:(\d+):(\d+)$/m)
  if (!match || +match[1] < 1 || +match[1] > doc.lines) return
  const line = doc.line(+match[1])
  // The compiler expands a tab to four spaces in the displayed excerpt.
  const width = message.match(/^ *\| *(\^+)/m)?.[1].length ?? 1
  function position(column: number) {
    let index = 0
    for (let col = 1; col < column && index < line.length; index++)
      col += line.text[index] === "\t" ? 4 : 1
    return line.from + index
  }
  return {
    from: position(+match[2]),
    to: position(+match[2] + width),
    severity: message.startsWith("inconclusive[") ? "warning" : "error",
    message: message.split("\n")[0],
  }
}
