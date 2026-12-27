import { readFileSync } from "node:fs"
import { relative } from "node:path"
import { getRequestListener } from "@hono/node-server"
import { unified, type RemarkPlugin } from "@astrojs/markdown-remark"
import starlight from "@astrojs/starlight"
import { svelte } from "@sveltejs/vite-plugin-svelte"
import { defineConfig, passthroughImageService } from "astro/config"
import rehypeKatex from "rehype-katex"
import remarkMath from "remark-math"
import { visit } from "unist-util-visit"
import { parse } from "yaml"
import { playground } from "./server.ts"
import { foxRules } from "./src/languages.ts"

const site = parse(readFileSync("site.yml", "utf8"))
const patterns = foxRules(readFileSync("../spec/Fox.g4", "utf8")).map(({ name, regex }) => ({ name, match: regex.source }))

// Keep relative links usable on GitHub and in downloaded Markdown.
const guideLinks: RemarkPlugin = () => (tree, file) => {
  const page = new URL(relative("..", file.path), site.url)
  visit(tree, "link", (link, _index, parent) => {
    if (/^(?:\w+:|#|\/\/)/.test(link.url)) return
    const url = new URL(link.url, page)
    link.url = url.pathname.replace(/^\/docs\/content\//, "/").replace(/\.md$/, "/") + url.search + url.hash
    if (url.pathname !== "/docs/content/playground.md" || !link.title || parent?.type !== "paragraph" || parent.children.length !== 1) return
    parent.data = { hName: "fox-example", hProperties: {
      className: ["inline-playground", "not-content"], "data-pagefind-ignore": "",
      link: link.url, marker: link.title, label: link.children[0]?.type === "text" ? link.children[0].value : "Example",
    } }
  })
}

export default defineConfig({
  site: site.url, image: { service: passthroughImageService() },
  outDir: "../target/site",
  redirects: site.redirects,
  server: { port: 8000 },
  integrations: [starlight({
    title: site.title, description: site.description, sidebar: site.sidebar,
    logo: { src: "../assets/fox.svg" }, favicon: "/assets/fox.svg",
    social: [{ icon: "github", label: "GitHub", href: site.repo }],
    head: [{ tag: "link", attrs: { rel: "describedby", href: "/llms.txt" } }],
    markdown: { processedDirs: ["."] },
    expressiveCode: { shiki: { langs: [{ name: "fox", scopeName: "source.fox", repository: {}, patterns }] } },
    components: { SiteTitle: "./src/Navigation.astro", MarkdownContent: "./src/Guide.astro", EditLink: "./src/Source.astro" },
    customCss: ["./src/fonts.css", "./src/system.css"],
  })],
  markdown: { processor: unified({
    smartypants: false, remarkPlugins: [[remarkMath, { singleDollarTextMath: false }], guideLinks],
    rehypePlugins: [[rehypeKatex, { output: "mathml", strict: "error" }]],
  }) },
  vite: {
    build: { rolldownOptions: { output: { codeSplitting: { groups: [
      { name: "editor", test: /node_modules\/(?:@codemirror|@lezer)\// },
    ] } } } },
    server: { fs: { allow: [".."] } },
    plugins: [svelte(), {
      name: "vowfox-compiler",
      configureServer(server) {
        const api = getRequestListener(playground().fetch)
        server.middlewares.use((req, res, next) => req.url?.startsWith("/api/") ? api(req, res) : next())
      },
    }],
  },
})
