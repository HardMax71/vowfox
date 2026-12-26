import { StreamLanguage } from "@codemirror/language"
import { simpleMode } from "@codemirror/legacy-modes/mode/simple-mode"
import { foxPatterns } from "./fox.ts"

export function foxLanguage(grammar: string) {
  return StreamLanguage.define(simpleMode({
    start: [
      ...Object.entries(foxPatterns(grammar)).map(([token, regex]) => ({ token, regex })),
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
