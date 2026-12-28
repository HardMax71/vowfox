import { HighlightStyle, StreamLanguage, syntaxHighlighting } from "@codemirror/language"
import { simpleMode } from "@codemirror/legacy-modes/mode/simple-mode"
import { tags } from "@lezer/highlight"

// Shiki uses the TextMate scope, CodeMirror uses the token.
export function foxRules(grammar: string) {
  const [rules] = grammar.split("\nDECIMAL :")
  const keywords = Array.from(rules.matchAll(/'([a-z_]+)'/g), match => match[1])
  return [
    { token: "comment", name: "comment", regex: /\/\/.*/ },
    { token: "string", name: "string", regex: /"[^"]*"|@\w+/ },
    { token: "number", name: "constant.numeric", regex: /\d+(\.\d+)?(ms|min|h|s|d)?/ },
    { token: "typeName", name: "entity.name.type", regex: /[A-Z]\w*/ },
    { token: "keyword", name: "keyword.control", regex: new RegExp("\\b(" + keywords.join("|") + ")\\b") },
    { token: "operator", name: "keyword.operator", regex: /->|[<>=|!]+/ },
  ]
}

export function foxLanguage(grammar: string) {
  return StreamLanguage.define(simpleMode({
    start: [...foxRules(grammar), { regex: /\{/, indent: true }, { regex: /\}/, dedent: true }],
  }))
}

export const lean = StreamLanguage.define(simpleMode({
  start: [
    { regex: /--.*/, token: "comment" },
    { regex: /"(?:[^"\\]|\\.)*"/, token: "string" },
    { regex: /\b(import|open|namespace|end|def|structure|inductive|deriving|where|match|with|if|then|else|let|do|return|set_option)\b/, token: "keyword" },
    { regex: /[A-Z]\w*/, token: "typeName" },
    { regex: /\d+/, token: "number" },
  ],
}))

export const colors = syntaxHighlighting(HighlightStyle.define([
  { tag: [tags.keyword, tags.operator], color: "var(--sl-color-text-accent)", fontWeight: "bold" },
  { tag: [tags.typeName, tags.className, tags.definition(tags.variableName)], color: "var(--sl-color-blue-high)" },
  { tag: [tags.number, tags.string], color: "var(--sl-color-green-high)" },
  { tag: tags.comment, color: "var(--wa-color-text-quiet)", fontStyle: "italic" },
]))
