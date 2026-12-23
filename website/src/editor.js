import { basicSetup } from "codemirror"
import { HighlightStyle, StreamLanguage, syntaxHighlighting } from "@codemirror/language"
import { simpleMode } from "@codemirror/legacy-modes/mode/simple-mode"
import { setDiagnostics } from "@codemirror/lint"
import { EditorState } from "@codemirror/state"
import { EditorView, keymap } from "@codemirror/view"
import { tags } from "@lezer/highlight"
import grammar from "../../spec/Fox.g4"

const keywords = new Set(Array.from(grammar.matchAll(/'([a-z]+)'/g), match => match[1]))
const vow = StreamLanguage.define(simpleMode({
  start: [
    { regex: /\/\/.*/, token: "comment" },
    { regex: /"[^"]*"|@\w+/, token: "string" },
    { regex: /\d+(\.\d+)?(ms|min|h|s)?/, token: "number" },
    { regex: /[A-Z]\w*/, token: "typeName" },
    { regex: /[a-z]\w*/, token: ([word]) => keywords.has(word) ? "keyword" : "variableName" },
    { regex: /->|[<>=|!]+/, token: "operator" },
    { regex: /\{/, indent: true },
    { regex: /\}/, dedent: true },
  ],
}))

const lean = StreamLanguage.define(simpleMode({
  start: [
    { regex: /--.*/, token: "comment" },
    { regex: /"(?:[^"\\]|\\.)*"/, token: "string" },
    { regex: /\b(import|open|namespace|end|def|structure|inductive|deriving|where|match|with|if|then|else|let|do|return|set_option)\b/, token: "keyword" },
    { regex: /[A-Z]\w*/, token: "typeName" },
    { regex: /\d+/, token: "number" },
  ],
}))

const colors = syntaxHighlighting(HighlightStyle.define([
  { tag: [tags.keyword, tags.operator], color: "var(--link)", fontWeight: "var(--semibold)" },
  { tag: [tags.typeName, tags.className, tags.definition(tags.variableName)], color: "var(--syntax)" },
  { tag: [tags.number, tags.string], color: "var(--success)" },
  { tag: tags.comment, color: "var(--muted)", fontStyle: "italic" },
]))

export function sourceState(doc, onEdit, check) {
  return EditorState.create({ doc, extensions: [
    keymap.of([{ key: "Mod-Enter", run: () => { check(); return true } }]),
    basicSetup, vow, colors, EditorView.lineWrapping,
    EditorView.contentAttributes.of({ "aria-label": "Fox source" }),
    EditorView.updateListener.of(update => {
      if (update.docChanged) onEdit(update.state.doc.toString())
    }),
  ] })
}

export function leanState(doc) {
  return EditorState.create({ doc, extensions: [
    lean, colors, EditorView.lineWrapping,
    EditorState.readOnly.of(true), EditorView.editable.of(false),
    EditorView.contentAttributes.of({ "aria-label": "Generated Lean", tabindex: "0" }),
  ] })
}

export function showDiagnostic(editor, output, jump) {
  const match = output.match(/\bline (\d+)\b/)
  const { state } = editor
  if (!match || +match[1] < 1 || +match[1] > state.doc.lines) {
    jump.hidden = true
    editor.dispatch(setDiagnostics(state, []))
    return
  }
  const line = state.doc.line(+match[1])
  const from = line.from + line.text.length - line.text.trimStart().length
  const to = line.to
  editor.dispatch(setDiagnostics(state, [{ from, to, severity: "error", message: output.split("\n")[0] }]))
  jump.hidden = false
  jump.textContent = "Go to line " + line.number
  jump.onclick = () => {
    editor.dispatch({ selection: { anchor: from, head: to }, effects: EditorView.scrollIntoView(from, { y: "center" }) })
    editor.focus()
  }
}
