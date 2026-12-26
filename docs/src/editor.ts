import { basicSetup } from "codemirror"
import { HighlightStyle, syntaxHighlighting } from "@codemirror/language"
import { foxLanguage, lean } from "./languages.ts"
import { type Diagnostic, setDiagnostics } from "@codemirror/lint"
import { EditorState } from "@codemirror/state"
import { EditorView, keymap } from "@codemirror/view"
import { tags } from "@lezer/highlight"
import grammar from "../../spec/Fox.g4?raw"

const vow = foxLanguage(grammar)

const colors = syntaxHighlighting(HighlightStyle.define([
  { tag: [tags.keyword, tags.operator], color: "var(--link)", fontWeight: "var(--semibold)" },
  { tag: [tags.typeName, tags.className, tags.definition(tags.variableName)], color: "var(--syntax)" },
  { tag: [tags.number, tags.string], color: "var(--success)" },
  { tag: tags.comment, color: "var(--muted)", fontStyle: "italic" },
]))

export { EditorView }

export function sourceState(doc: string, onEdit: (text: string) => void, check: () => void, label = "Fox source") {
  return EditorState.create({ doc, extensions: [
    keymap.of([{ key: "Mod-Enter", run: () => { check(); return true } }]),
    basicSetup, vow, colors, EditorView.lineWrapping,
    EditorView.contentAttributes.of({ "aria-label": label }),
    EditorView.updateListener.of(update => {
      if (update.docChanged) onEdit(update.state.doc.toString())
    }),
  ] })
}

export function leanState(doc: string) {
  return EditorState.create({ doc, extensions: [
    lean, colors, EditorView.lineWrapping,
    EditorState.readOnly.of(true), EditorView.editable.of(false),
    EditorView.contentAttributes.of({ "aria-label": "Generated Lean", tabindex: "0" }),
  ] })
}

function diagnostic(state: EditorState, message: string): Diagnostic | undefined {
  const match = message.match(/^ *--> .+?:(\d+):(\d+)$/m)
  if (!match || +match[1] < 1 || +match[1] > state.doc.lines) return
  const line = state.doc.line(+match[1])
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

export function showDiagnostic(editor: EditorView, output: string, jump: HTMLElement) {
  const { state } = editor
  const issues = output.split(/\n\n(?=error\[|inconclusive\[)/)
    .map(message => diagnostic(state, message)).filter(issue => issue !== undefined)
  editor.dispatch(setDiagnostics(state, issues))
  jump.hidden = !issues.length
  if (!issues.length) return
  const { from, to } = issues[0]
  jump.textContent = "Go to line " + state.doc.lineAt(from).number
  jump.onclick = () => {
    editor.dispatch({ selection: { anchor: from, head: to }, effects: EditorView.scrollIntoView(from, { y: "center" }) })
    editor.focus()
  }
}
