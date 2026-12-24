import { readFileSync } from "node:fs"
import katex from "katex"

const formulas = JSON.parse(readFileSync(0, "utf8"))
const rendered = formulas.map(([tex, displayMode]) =>
  katex.renderToString(tex, { displayMode, output: "mathml", strict: "error" })
)
process.stdout.write(JSON.stringify(rendered))
