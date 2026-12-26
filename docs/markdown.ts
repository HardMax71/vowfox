import { readFileSync } from "node:fs"
import { foxPatterns } from "./src/fox.ts"
import { bugExamples } from "./src/examples.ts"
import { load } from "cheerio"
import GithubSlugger from "github-slugger"
import type { TemplateDelegate } from "handlebars"
import katex from "katex"
import { Marked, type Tokens } from "marked"
import { createHighlighter } from "shiki"

type Example = { title: string, name: string, source: string }
export const route = (file: string) => file === "index.md" ? "/" : "/" + file.replace(/\.md$/, "/")
const themes = { light: "github-light", dark: "github-dark" }
const scopes = { comment: "comment", string: "string", number: "constant.numeric", typeName: "entity.name.type",
  keyword: "keyword.control", operator: "keyword.operator" }
const fox = foxPatterns(readFileSync("../spec/Fox.g4", "utf8"))
const patterns = Object.entries(scopes).map(([key, name]) => ({ name, match: fox[key as keyof typeof fox].source }))
const highlighter = await createHighlighter({
  themes: Object.values(themes), langs: ["shellscript", "lean4", "json", "python", "scala", "rust",
    { name: "fox", scopeName: "source.fox", repository: {}, patterns }],
})

const parser = new Marked({
  extensions: [
    { level: "inline", name: "formula", start: src => src.indexOf("\\("),
      tokenizer(src) {
        const match = /^\\\((.+?)\\\)/.exec(src)
        if (match) return { type: "formula", raw: match[0], text: match[1] }
      },
      renderer: token => katex.renderToString(token.text, { output: "mathml", strict: "error" }),
    },
    { level: "block", name: "display", start: src => src.indexOf("$$\n"),
      tokenizer(src) {
        const match = /^\$\$\n([\s\S]+?)\n\$\$(?:\n|$)/.exec(src)
        if (match) return { type: "display", raw: match[0], text: match[1] }
      },
      renderer: token => katex.renderToString(token.text, { displayMode: true, output: "mathml", strict: "error" }),
    },
  ],
  renderer: {
    code({ text, lang }: Tokens.Code) {
      return highlighter.codeToHtml(text, { lang: lang || "text", themes })
    },
  },
})

export function render(file: string, source: string, examples: Example[], panel: TemplateDelegate) {
  const $ = load(parser.parse(source, { async: false }), null, false)
  const title = $("h1").first().text()
  const front = ["index.md", "playground.md"].includes(file)
  const description = front ? $("h1 + p").first().text() : undefined
  if (front) $("h1, h1 + p").remove()

  const slugger = new GithubSlugger()
  $(":header").each((_, node) => {
    const id = slugger.slug($(node).text())
    $(node).attr("id", id).append($('<a class="permalink" aria-label="Permalink">¶</a>').attr("href", "#" + id))
  })
  const ids = new Set($("[id]").map((_, el) => el.attribs.id).get())
  $("a[href]").each((_, node) => {
    const href = node.attribs.href
    if (/^(?:\w+:|#|\/\/)/.test(href)) return
    const url = new URL(href, "https://local/" + file)
    $(node).attr("href", url.pathname.replace(/\.md$/, "/") + url.search + url.hash)
  })

  const editors = $('p > a[title][href^="/playground/?"]:only-child')
  editors.each((_, el) => {
    const { href, title: focus } = el.attribs
    const params = new URLSearchParams(href.split("?")[1])
    const broken = params.has("bug")
    const key = broken ? bugExamples.get(params.get("bug")!) : params.get("example")
    const example = examples.find(e => e.name === key + ".vow")
    if (!example) throw Error(`Unknown playground example in ${file}: ${href}`)
    const line = example.source.split(focus)[0].split("\n").length
    const bug = Array.from(bugExamples).find(([, name]) => name === key)?.[0]
    $(el).parent().replaceWith(panel({ ...example, label: $(el).text(), url: href, line, broken,
      bug: broken || focus.startsWith("when amount <") ? bug : undefined }))
  })
  $("pre.shiki").wrap('<div class="highlight"></div>').each((i, el) => {
    $(el).find("code").attr("id", "sample-" + i)
    $(el).after($('<wa-copy-button copy-label="Copy code"></wa-copy-button>').attr("from", "sample-" + i))
  })
  const content = $.html()
  $("script, annotation, [data-search-exclude], .permalink").remove()
  const headings = $("h2").map((_, h) => ({ id: h.attribs.id, text: $(h).text() })).get()
  const base = route(file)
  const search = [{ title, body: $.root().children().first().nextUntil("h2").text() || $.text(), url: base },
    ...$("h2").map((_, h) => ({ title: title + " / " + $(h).text(), body: $(h).nextUntil("h2").text(),
      url: base + "#" + h.attribs.id })).get()]
  return { title, description, content, ids, headings, search, inline: !!editors.length }
}
