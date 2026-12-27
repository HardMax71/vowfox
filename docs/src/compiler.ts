import type { Diagnostic } from "@codemirror/lint"
import type { Text } from "@codemirror/state"

import type { CompilerResult } from "../server.ts"

type Variant = "success" | "warning" | "danger"
export type Action = "check" | "preview"
type Report = Pick<CompilerResult, "output" | "diagnostics"> & { files: Record<string, string> }
export type Result = Report & { status: string, variant: Variant }
const styles = [
  ["error", /^error\[|^ *\| *\^/],
  ["warning", /^inconclusive\[|^warning:|^partial  /],
  ["success", /^ok  |^ *= help:/],
  ["case", /^ *= *(input|expected|found):/],
] as const

export function reportLines(output: string) {
  return output.split(/(?<=\n)/).map(text => ({
    text,
    style: text.trimStart().startsWith("--> ") ? "location" : styles.find(([, pattern]) => pattern.test(text))?.[0],
  }))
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
    const { output, files, diagnostics, status } = await response.json() as Report & { status?: CompilerResult["status"] }
    const result = (status: string, variant: Variant) => ({ status, variant, output, files, diagnostics })
    if (response.status === 429 || response.status >= 500) return result("Unavailable", "warning")
    if (status === "inconclusive") return result("Inconclusive", "warning")
    if (status === "partial") return result("Partial coverage", "warning")
    const elapsed = ((performance.now() - start) / 1000).toFixed(2)
    const outcome = action === "preview" ? "Recovered" : "Passed"
    return result((response.ok ? outcome : "Failed") + " in " + elapsed + "s", response.ok ? "success" : "danger")
  } catch {
    return {
      status: "Unavailable", variant: "danger", files: {}, diagnostics: [],
      output: "Could not reach the compiler. Try again in a few seconds. Your edits are still here.",
    }
  }
}

export function diagnostics(doc: Text, issues: Report["diagnostics"]) {
  return issues.map(issue => diagnostic(doc, issue)).filter(issue => issue !== undefined)
}

function diagnostic(doc: Text, issue: Report["diagnostics"][number]): Diagnostic | undefined {
  if (!issue.line || !issue.column || issue.line > doc.lines) return
  const line = doc.line(issue.line)
  // Fox expands each tab to four spaces in a diagnostic.
  function position(column: number) {
    let index = 0
    for (let col = 1; col < column && index < line.length; index++)
      col += line.text[index] === "\t" ? 4 : 1
    return line.from + index
  }
  return {
    from: position(issue.column),
    to: position(issue.column + (issue.width ?? 1)),
    severity: issue.severity === "inconclusive" ? "warning" : "error",
    message: issue.message,
  }
}
