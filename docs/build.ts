import { cpSync, existsSync, globSync, lstatSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { basename, dirname, join } from "node:path"
import { gzipSync } from "node:zlib"
import { buildSync } from "esbuild"
import Handlebars from "handlebars"
import { parse as parseHTML, type DefaultTreeAdapterTypes as HTML } from "parse5"
import { parse as yaml } from "yaml"
import { render, route } from "./markdown.ts"

type Link = Record<string, string>
type Config = {
  title: string, description: string, url: string, repo: string,
  nav: Record<string, Record<string, string | Link[]>[]>[],
  examples: Link, redirects: Link,
}

const output = join(import.meta.dirname, "../target/site")
const read = (file: string) => readFileSync(file, "utf8")
const template = (name: string) => Handlebars.compile(read(`theme/${name}.html`))
const icons: Link = { play: "player-play", sync: "refresh" }
Handlebars.registerHelper("icon", (name: string) => read(`node_modules/@tabler/icons/icons/outline/${icons[name] ?? name}.svg`))
Handlebars.registerHelper("json", value => JSON.stringify(value).replaceAll("<", "\\u003c"))

function write(file: string, data: string | Uint8Array) {
  const path = join(output, file)
  mkdirSync(dirname(path), { recursive: true })
  writeFileSync(path, data)
}

function assets() {
  const outdir = join(output, "assets/generated")
  cpSync("theme/assets", join(output, "assets"), { recursive: true })
  buildSync({
    entryPoints: ["site.ts", "samples.ts", "init.ts", "redirect.ts", "controls.ts", "playground.ts", "inline.ts", "fonts.css"].map(f => "src/" + f),
    outdir, loader: { ".g4": "text", ".woff2": "file" },
    bundle: true, format: "esm", splitting: true, minify: true, legalComments: "linked",
  })
  for (const [file, pkg] of Object.entries({
    inter: "@fontsource-variable/inter", "jetbrains-mono": "@fontsource-variable/jetbrains-mono", icons: "@tabler/icons",
  })) cpSync("node_modules/" + pkg + "/LICENSE", join(outdir, file + "-license.txt"))
  const files = globSync(["examples/**/*.vow", "examples/*.lean", "examples/replay/*.{json,jsonl}",
    "spec/Fox.g4", "Fox/**/*.lean", "assets/fox.svg"], { cwd: ".." })
  for (const file of files) {
    const source = join("..", file)
    if (lstatSync(source).isFile()) cpSync(source, join(output, file))
  }
}

function navigation(config: Config) {
  const links = (items: Link[]) => items.flatMap(item =>
    Object.entries(item).map(([label, file]) => ({ label, file, url: route(file) })))
  return config.nav.flatMap(section => Object.entries(section).map(([label, items]) => {
    const groups = items.flatMap(item => Object.entries(item).map(([title, children]) =>
      typeof children === "string" ? { title: "", links: links([{ [title]: children }]) } : { title, links: links(children) }))
    return { label, groups, url: groups[0].links[0].url }
  }))
}

// Markdown downloads mirror the repository, except docs/content maps to the site root.
function markdown(file: string) {
  const technical = file.startsWith("docs/")
  const depth = file.split("/").length - 1
  const prefix = technical ? "../".repeat(depth - 1) + "content/" : "../".repeat(depth + 2)
  const raw = read((technical ? "../" : "content/") + file).replaceAll("](" + prefix, "](" + "../".repeat(depth))
  const header = /^---\n([\s\S]*?)\n---\n+/.exec(raw)
  const meta: { description?: string, title?: string, template?: string } = header ? yaml(header[1]) : {}
  const body = raw.slice(header?.[0].length ?? 0)
  const download = meta.title ? `# ${meta.title}\n\n${meta.description}\n\n${body}` : body
  write(file, download)
  if (file === "get-started.md") write("README.md", download)
  return { body, meta }
}

function indexHtml(html: string) {
  const ids = new Set<string>()
  const links = new Set<string>()
  function visit(node: HTML.Node) {
    if ("attrs" in node) for (const { name, value } of node.attrs) {
      if (name === "id") ids.add(value)
      if (name === "href" || name === "src") links.add(value)
    }
    if ("childNodes" in node) node.childNodes.forEach(visit)
  }
  visit(parseHTML(html))
  return { ids, links }
}

function validate(pages: Map<string, ReturnType<typeof indexHtml>>) {
  const broken = []
  for (const [path, { links }] of pages) for (const link of links) {
    const { origin, pathname, hash } = new URL(link, "https://local" + path)
    if (origin !== "https://local") continue
    const target = pages.get(pathname)
    const missing = target ? hash && !target.ids.has(decodeURIComponent(hash.slice(1))) : !existsSync(join(output, pathname))
    if (missing) {
      broken.push(`${path} → ${link}`)
    }
  }
  if (broken.length) throw Error("Broken links\n" + broken.join("\n"))
}

export function build(dev = false) {
  rmSync(output, { recursive: true, force: true })
  assets()
  const config: Config = yaml(read("site.yml"))
  const sections = navigation(config)
  const guides = sections.flatMap(s => s.groups.flatMap(g => g.links))
  const start = [{ label: "Home", file: "index.md", url: "/" }, { label: "Playground", file: "playground.md", url: "/playground/" }]
  const examples = Object.entries(config.examples).map(([title, path]) =>
    ({ title, name: basename(path), source: read("../examples/" + path) }))
  const panel = template("partials/inline-playground")
  const main = template("main")
  const pages = [...start, ...guides].map(({ file, url }) => {
    const { body, meta } = markdown(file)
    const page = render(file, body, examples, panel, meta.title)
    if (!page.title) throw Error(`Missing title in ${file}`)
    const description = meta.description ?? config.description
    const content = meta.template
      ? template(meta.template.slice(0, -5))({ ...page, examples, description }) : page.content
    return { ...page, url, file, description, content, ids: indexHtml(content).ids }
  })
  const index = new Map<string, ReturnType<typeof indexHtml>>()
  for (const page of pages) {
    const i = guides.findIndex(g => g.file === page.file)
    const moved: Link = {}
    if (i >= 0) for (const child of pages) {
      if (child.url.startsWith(page.url)) for (const id of child.ids) {
        if (!page.ids.has(id)) moved[id] = child.url
      }
    }
    const html = main({
      ...page, repo: config.repo, dev, canonical: new URL(page.url, config.url).href,
      article: i >= 0, playground: page.file === "playground.md", moved: Object.keys(moved).length ? moved : null,
      previous: guides[i - 1], next: guides[i + 1],
      sections: sections.map(s => ({
        ...s, active: s.groups.some(g => g.links.some(l => l.url === page.url)),
        groups: s.groups.map(g => ({ ...g, links: g.links.map(l => ({ ...l, current: l.url === page.url })) })),
      })),
    })
    write(page.url + "index.html", html)
    index.set(page.url, indexHtml(html))
  }
  const redirect = template("redirect")
  for (const [from, to] of Object.entries(config.redirects)) {
    const path = route(from)
    const html = redirect({ target: route(to) })
    write(path + "index.html", html)
    index.set(path, indexHtml(html))
  }
  write("search.json", JSON.stringify(pages.flatMap(p => p.search)))
  const lines = ["# " + config.title, "", "> " + config.description]
  const groups = [{ title: "Start here", links: start }, ...sections.flatMap(s =>
    s.groups.map(g => ({ title: g.title || s.label, links: g.links })))]
  for (const { title, links } of groups) {
    lines.push("", "## " + title, "", ...links.map(l => `- [${l.label}](${new URL(l.file, config.url)})`))
  }
  write("llms.txt", lines.join("\n") + "\n")
  write("sitemap.xml", '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
    + pages.map(p => `<url><loc>${new URL(p.url, config.url)}</loc></url>\n`).join("") + "</urlset>\n")
  write("sitemap.xml.gz", gzipSync(read(join(output, "sitemap.xml"))))
  const missing = main({
    title: "Page not found", description: config.description, repo: config.repo, dev, sections,
    content: '<article class="md-typeset home"><h1>Page not found</h1><a href="/get-started/">Getting started</a></article>',
  })
  write("404.html", missing)
  index.set("/404.html", indexHtml(missing))
  validate(index)
  console.log(`Built ${pages.length} pages and ${Object.keys(config.redirects).length} redirects`)
}

if (import.meta.main) build()
