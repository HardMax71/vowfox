import { cpSync, globSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { basename, dirname, join, relative, resolve } from "node:path"
import { gzipSync } from "node:zlib"
import Handlebars from "handlebars"
import { parse } from "yaml"
import { render, route } from "./markdown.ts"

type Files = Record<string, string>
type Site = { url: string, description: string, nav: Record<string, Record<string, Files>>, examples: Files, refundBugs: Files, redirects: Files }
export const pages = resolve("../target/pages")
export const downloads = resolve("../target/downloads")
const read = (file: string) => readFileSync(file, "utf8")
const template = (file: string) => Handlebars.compile(read("theme/" + file))
const links = (files: Files) => Object.entries(files).map(([label, file]) => ({ label, file, url: route(file) }))

Handlebars.registerHelper("eq", (a, b) => a === b)
Handlebars.registerHelper("icon", name => read(`node_modules/@tabler/icons/icons/outline/${name}.svg`))
Handlebars.registerHelper("json", value => JSON.stringify(value).replaceAll("<", "\\u003c"))

function write(file: string, data: string | Uint8Array) {
  const path = join(file.endsWith(".html") ? pages : downloads, file)
  mkdirSync(dirname(path), { recursive: true })
  writeFileSync(path, data)
}

function assets() {
  const files = globSync(["examples/**/*.vow", "examples/*.lean", "examples/replay/*.{json,jsonl}",
    "spec/Fox.g4", "Fox/**/*.lean", "assets/fox.svg"], { cwd: "..", withFileTypes: true })
  for (const file of files) if (file.isFile()) {
    const path = join(file.parentPath, file.name)
    cpSync(path, join(downloads, relative("..", path)))
  }
  cpSync("theme/assets/leap.svg", join(downloads, "assets/leap.svg"))
  for (const pkg of ["@fontsource-variable/inter", "@fontsource-variable/jetbrains-mono", "@tabler/icons"])
    write(`assets/${basename(pkg)}-license.txt`, read(`node_modules/${pkg}/LICENSE`))
}

// The public Markdown tree mirrors the repository with docs/content at its root.
function markdown(file: string) {
  const technical = file.startsWith("docs/")
  const depth = file.split("/").length - 1
  const prefix = technical ? "../".repeat(depth - 1) + "content/" : "../".repeat(depth + 2)
  const source = read((technical ? "../" : "content/") + file).replaceAll("](" + prefix, "](" + "../".repeat(depth))
  write(file, source)
  return source
}

export function buildPages() {
  const config: Site = parse(read("site.yml"))
  const sections = Object.entries(config.nav).map(([label, entries]) => {
    const groups = Object.entries(entries).map(([title, files]) => ({ title, links: links(files) }))
    return { label, groups, url: groups[0].links[0].url }
  })
  const start = { title: "Start here", links: links({ Home: "index.md", Playground: "playground.md" }) }
  const groups = [start, ...sections.flatMap(s => s.groups)]
  const guides = sections.flatMap(s => s.groups.flatMap(g => g.links.map(l => ({ ...l, section: s.label }))))
  const examples = Object.entries(config.examples).map(([title, path]) => {
    const source = read("../examples/" + path)
    const bug = config.refundBugs[path]
    const automatic = bug && source.replace("when amount <", "when amount <=")
    return { title, name: basename(path), source, bug, automatic }
  })
  const main = template("main.html")
  const documents = [...guides, ...start.links].map(({ file, url }, i) => {
    const page = render(file, markdown(file), examples)
    return { ...page, file, url, canonical: new URL(url, config.url).href, section: guides[i]?.section,
      previous: guides[i - 1], next: guides[i + 1], playground: file === "playground.md" }
  })
  for (const page of documents) {
    const moved = new Map<string, string>()
    for (const child of documents.filter(p => page.section && p.url.startsWith(page.url))) {
      for (const id of child.ids) if (!page.ids.has(id)) moved.set(id, child.url)
    }
    const content = page.section ? page.content : template(page.playground ? "playground.html" : "home.html")({ ...page, examples })
    write(page.url + "index.html", main({
      ...config, ...page, content, sections, interactive: page.inline || page.playground, description: page.description ?? config.description,
      moved: moved.size && Object.fromEntries(moved),
    }))
  }
  const redirect = template("redirect.html")
  for (const [from, to] of Object.entries(config.redirects)) {
    const target = route(to)
    write(route(from) + "index.html", redirect({ target, canonical: new URL(target, config.url).href }))
  }
  write("404.html", main({ ...config, sections, title: "Page not found", content: read("theme/404.html") }))
  write("search.json", JSON.stringify(documents.flatMap(page => page.search)))
  write("llms.txt", template("llms.txt")({ ...config, groups }))
  const sitemap = template("sitemap.xml")({ pages: documents })
  write("sitemap.xml", sitemap)
  write("sitemap.xml.gz", gzipSync(sitemap))
  cpSync(join(downloads, "get-started.md"), join(downloads, "README.md"))
  assets()
}

for (const dir of [pages, downloads]) rmSync(dir, { recursive: true, force: true })
