import { readFileSync } from "node:fs"
import { StreamLanguage, type Language } from "@codemirror/language"
import { scala } from "@codemirror/legacy-modes/mode/clike"
import { json } from "@codemirror/legacy-modes/mode/javascript"
import { python } from "@codemirror/legacy-modes/mode/python"
import { rust } from "@codemirror/legacy-modes/mode/rust"
import { shell } from "@codemirror/legacy-modes/mode/shell"
import { classHighlighter, highlightCode, tags } from "@lezer/highlight"
import Handlebars from "handlebars"
import { foxLanguage, lean } from "./src/languages.ts"

const languages = new Map<string, Language>([
  ["fox", foxLanguage(readFileSync("../spec/Fox.g4", "utf8"))], ["lean", lean],
  ["sh", StreamLanguage.define(shell)], ["json", StreamLanguage.define({ ...json, tokenTable: { property: tags.propertyName } })],
  ["python", StreamLanguage.define(python)], ["scala", StreamLanguage.define(scala)],
  ["rust", StreamLanguage.define(rust)],
])

export function highlight(code: string, lang = "") {
  const language = languages.get(lang)
  if (!language) return Handlebars.escapeExpression(code)
  let html = ""
  highlightCode(code, language.parser.parse(code), classHighlighter, (token, classes) => {
    const safe = Handlebars.escapeExpression(token)
    html += classes ? `<span class="${classes}">${safe}</span>` : safe
  }, () => { html += "\n" })
  return html
}
