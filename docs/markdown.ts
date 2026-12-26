import { basename } from "node:path"
import { Marked, type Tokens } from "marked"
import { parseFragment, type DefaultTreeAdapterTypes as HTML } from "parse5"
import katex from "katex"
import Handlebars from "handlebars"
import { highlight } from "./highlight.ts"

export type Example = { title: string, name: string, source: string }
export const route = (file: string) => file === "index.md" ? "/" : "/" + file.slice(0, -3) + "/"

function text(node: HTML.Node): string {
  if ("value" in node) return node.value
  if ("tagName" in node && (["script", "annotation"].includes(node.tagName)
      || node.attrs.some(a => a.name === "data-search-exclude"))) return ""
  return "childNodes" in node ? node.childNodes.map(text).join("") : ""
}

const bugs: Record<string, string> = { refunds: "refund", limit: "limit" }

function playground(link: Tokens.Link, examples: Example[], template: Handlebars.TemplateDelegate) {
  const match = /^\/playground\/\?(example|bug)=(\w+)$/.exec(link.href)
  if (!match || !link.title) return false
  const broken = match[1] === "bug"
  const key = broken ? bugs[match[2]] : match[2]
  const example = examples.find(e => basename(e.name, ".vow") === key)
  if (!example) throw Error(`Unknown playground example: ${match[2]}`)
  const focus = link.title
  const parts = example.source.split(focus)
  if (parts.length !== 2) throw Error(`Expected one occurrence of "${focus}" in ${example.name}`)
  const bug = Object.keys(bugs).find(k => bugs[k] === key)
  return template({
    ...example, label: link.text, url: link.href, line: parts[0].split("\n").length,
    bug: broken || focus.startsWith("when amount <") ? bug : undefined, broken,
  })
}

function formula(tex: string, displayMode: boolean) {
  return katex.renderToString(tex, { displayMode, output: "mathml", strict: "error" })
}

export function render(file: string, source: string, examples: Example[], panel: Handlebars.TemplateDelegate, title = "") {
  const headings: { id: string, text: string }[] = []
  const ids = new Set<string>()
  let inline = false
  let samples = false
  const tab = /^=== "([^"\n]+)"\n((?:(?:    [^\n]*)?\n|    [^\n]+$)+)/
  const parser = new Marked({
    extensions: [
      {
        name: "tabs", level: "block", start: src => src.indexOf('=== "'),
        tokenizer(src) {
          const items = []
          let raw = ""
          for (let m = tab.exec(src); m; m = tab.exec(src.slice(raw.length))) {
            items.push({ label: m[1], tokens: this.lexer.blockTokens(m[2].replace(/^    /gm, "")) })
            raw += m[0]
          }
          if (items.length) return { type: "tabs", raw, items, tokens: items.flatMap(item => item.tokens) }
        },
        renderer(token) {
          samples = true
          const items: { label: string, tokens: Tokens.Generic[] }[] = token.items
          const tabs = items.map(({ label }, i) => `<wa-tab panel="item-${i}">${Handlebars.escapeExpression(label)}</wa-tab>`)
          const panels = items.map(({ tokens }, i) => `<wa-tab-panel name="item-${i}">${this.parser.parse(tokens)}</wa-tab-panel>`)
          return `<wa-tab-group class="samples wa-brand-orange">${tabs.join("")}${panels.join("")}</wa-tab-group>`
        },
      },
      {
        name: "formula", level: "inline", start: src => src.indexOf("\\("),
        tokenizer(src) {
          const m = /^\\\((.+?)\\\)/.exec(src)
          if (m) return { type: "formula", raw: m[0], text: m[1] }
        },
        renderer: token => formula(token.text, false),
      },
      {
        name: "display", level: "block", start: src => src.indexOf("$$\n"),
        tokenizer(src) {
          const m = /^\$\$\n([\s\S]+?)\n\$\$(?:\n|$)/.exec(src)
          if (m) return { type: "display", raw: m[0], text: m[1] }
        },
        renderer: token => formula(token.text, true),
      },
    ],
    walkTokens(token) {
      if (token.type !== "link" && token.type !== "image") return
      if (/^(?:\w+:|#|\/\/)/.test(token.href)) return
      const url = new URL(token.href, "https://local/" + file)
      token.href = url.pathname.replace(/\.md$/, "/") + url.search + url.hash
    },
    renderer: {
      heading({ tokens, depth }) {
        const html = this.parser.parseInline(tokens)
        const label = text(parseFragment(html))
        const base = label.toLowerCase().replace(/[^\w\s-]/g, "").trim().replace(/[-\s]+/g, "-")
        let id = base
        for (let i = 1; ids.has(id); i++) id = base + "_" + i
        ids.add(id)
        if (depth === 1) title = label
        if (depth === 2) headings.push({ text: label, id })
        return `<h${depth} id="${id}">${html}<a class="permalink" href="#${id}" aria-label="Permalink">¶</a></h${depth}>\n`
      },
      paragraph({ tokens }) {
        if (tokens.length !== 1 || tokens[0].type !== "link") return false
        const html = playground(tokens[0] as Tokens.Link, examples, panel)
        if (html) inline = true
        return html
      },
      code({ text, lang }) {
        return `<div class="highlight"><pre><code class="language-${Handlebars.escapeExpression(lang ?? "")}">${highlight(text, lang)}\n</code></pre></div>\n`
      },
    },
  })
  const content = parser.parse(source, { async: false })
  const fragment = parseFragment(content)
  const search = []
  let entry = { title, body: "", url: route(file) }
  for (const child of fragment.childNodes) {
    if ("tagName" in child && child.tagName === "h2") {
      const id = child.attrs.find(a => a.name === "id")!.value
      if (entry.body.trim()) search.push(entry)
      entry = { title: title + " / " + headings.find(h => h.id === id)!.text, body: "", url: route(file) + "#" + id }
    } else if (!("tagName" in child && child.tagName === "h1")) {
      entry.body += text(child).replace(/\s+/g, " ").trim() + " "
    }
  }
  if (entry.body.trim()) search.push(entry)
  return { content, headings, title, inline, search, samples }
}
