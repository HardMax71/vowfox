import { StreamLanguage } from "@codemirror/language"
import { simpleMode } from "@codemirror/legacy-modes/mode/simple-mode"

export function foxLanguage(grammar: string) {
  const keywords = new Set(Array.from(grammar.matchAll(/'([a-z]+)'/g), match => match[1]))
  return StreamLanguage.define(simpleMode({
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
