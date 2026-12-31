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
import { playground } from "./server.ts"
import { resolveGuideLink } from "./src/guidePaths.ts"
import { foxRules } from "./src/languages.ts"

const site = "https://vowfox-site.fly.dev/"
const section = (label: string, directory: string) => ({
  label, collapsed: true, items: [{ autogenerate: { directory: `content/${directory}` } }],
})
const patterns = foxRules(readFileSync("../Fox/Syntax/Fox.g4", "utf8")).map(({ name, regex }) => ({ name, match: regex.source }))

// Keep relative links usable on GitHub and in downloaded Markdown.
const guideLinks: RemarkPlugin = () => (tree, file) => {
  const page = new URL(relative("content", file.path), site)
  visit(tree, "link", (link, _index, parent) => {
    const url = resolveGuideLink(page, link.url)
    if (!url) return
    if (url.origin !== page.origin) { link.url = url.href; return }
    link.url = url.pathname.replace(/\.md$/, "/") + url.search + url.hash
    if (url.pathname !== "/playground.md" || !link.title || parent?.type !== "paragraph" || parent.children.length !== 1) return
    parent.data = { hName: "fox-example", hProperties: {
      className: ["inline-playground", "not-content", "wa-stack", "wa-gap-s", "wa-body-s"], "data-pagefind-ignore": "",
      link: link.url, marker: link.title, label: link.children[0]?.type === "text" ? link.children[0].value : "Example",
    } }
  })
}

export default defineConfig({
  site, image: { service: passthroughImageService() },
  outDir: "../target/site",
  redirects: {
    "/guides/code-checks/": "/docs/verification/generate/",
    "/guides/commands/": "/docs/verification/commands/",
    "/guides/commitments/": "/docs/language/receipts/",
    "/guides/decision-checks/": "/docs/verification/results/",
    "/guides/flow-checks/": "/docs/verification/flows/",
    "/guides/host/": "/docs/verification/service/",
    "/guides/inputs/": "/docs/language/decisions/",
    "/guides/migrations/": "/docs/verification/migrate/",
    "/guides/preservation/": "/docs/semantics/code/",
    "/guides/scala/": "/docs/verification/generate/",
    "/guides/workers/": "/docs/language/timers/",
    "/FLOWS/": "/docs/language/flows/",
    "/JOURNAL/": "/docs/language/receipts/",
    "/LANGUAGE/": "/docs/language/",
    "/VERIFICATION/": "/docs/verification/",
    "/CONTRIBUTING/": "/get-started/",
    "/docs/review/": "/get-started/",
    "/docs/results/": "/docs/verification/results/",
    "/docs/handoffs/": "/docs/language/timers/",
    "/docs/changes/": "/docs/verification/migrate/",
    "/docs/agents/": "/get-started/",
    "/docs/examples/": "/business-examples/",
    "/docs/install/": "/docs/verification/",
    "/docs/commands/": "/docs/verification/commands/",
    "/docs/commitments/": "/docs/language/receipts/",
    "/docs/journal/": "/docs/language/receipts/",
    "/docs/flows/": "/docs/language/flows/",
    "/docs/startups/": "/docs/language/",
    "/docs/workers/": "/docs/language/timers/",
    "/docs/scala/": "/docs/verification/generate/",
    "/docs/host/": "/docs/verification/service/",
    "/docs/migrations/": "/docs/verification/migrate/",
    "/docs/decision-checks/": "/docs/verification/results/",
    "/docs/code-checks/": "/docs/verification/generate/",
    "/docs/flow-checks/": "/docs/verification/flows/",
    "/docs/inputs/": "/docs/language/decisions/",
    "/docs/preservation/": "/docs/semantics/code/",
    "/docs/agent-evaluation/": "/docs/verification/shared/",
    "/docs/CONTRIBUTING/": "/get-started/",
    "/editor/": "/get-started/",
  },
  server: { port: 8000 },
  integrations: [starlight({
    title: "Vowfox",
    description: "Find cases where a business rule would give someone the wrong outcome.",
    sidebar: [
      "get-started",
      { label: "Examples", collapsed: true, items: [
        section("Simple examples", "business-examples"),
        section("Advanced examples", "advanced-examples"),
      ] },
      { label: "Docs", collapsed: true, items: [
        "docs/technical",
        "docs/scope",
        section("Write a process", "docs/language"),
        section("Check and replay", "docs/verification/checks"),
        section("Check a flow", "docs/verification/flow-checks"),
        section("Use generated code", "docs/verification/generated-code"),
        section("How verification works", "docs/semantics"),
        section("Lean certificates", "docs/verification/lean"),
      ] },
      "playground",
    ],
    routeMiddleware: "./src/routeData.ts",
    logo: { src: "./src/assets/fox.svg" }, favicon: "/assets/fox.svg",
    social: [{ icon: "github", label: "GitHub", href: "https://github.com/HardMax71/vowfox" }],
    head: [{ tag: "link", attrs: { rel: "describedby", href: "/llms.txt" } }],
    markdown: { processedDirs: ["content"] },
    expressiveCode: { shiki: { langs: [{ name: "fox", scopeName: "source.fox", repository: {}, patterns }] } },
    components: { SiteTitle: "./src/astro/Navigation.astro", Sidebar: "./src/astro/Sidebar.astro", ThemeSelect: "./src/astro/Theme.astro", Hero: "./src/astro/Home.astro", MarkdownContent: "./src/astro/Guide.astro", EditLink: "./src/astro/Source.astro" },
    customCss: ["@fontsource-variable/familjen-grotesk/index.css", "./src/styles/site.css"],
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
    // Prebundling Svelte for the server loads Astro's modules twice, and every dev page returns 500.
    environments: { ssr: { optimizeDeps: { exclude: ["svelte"] } } },
    plugins: [svelte(), {
      name: "vowfox-compiler",
      configureServer(server) {
        const api = getRequestListener(playground().fetch)
        server.middlewares.use((req, res, next) => req.url?.startsWith("/api/") ? api(req, res) : next())
      },
    }],
  },
})
