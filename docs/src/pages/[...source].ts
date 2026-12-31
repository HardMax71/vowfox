import { globSync, readFileSync } from "node:fs"
import { posix } from "node:path"
import type { APIRoute, GetStaticPaths } from "astro"
import { getCollection } from "astro:content"
import { resolveGuideLink } from "../guidePaths.ts"

export const getStaticPaths = (async () => {
  const guides = await getCollection("docs")
  const pages = guides.map(({ id, data, body, filePath }) => {
    // Resolve links from the source file, then make them relative to the download.
    const page = new URL(posix.relative("content", filePath!), "file:///")
    const directory = posix.dirname("/" + id)
    const content = body?.trimStart().replace(/\]\(([^\s)]+)/g, (match, href) => {
      const url = resolveGuideLink(page, href)
      if (url?.protocol === "https:") return "](" + url.href
      return url ? "](" + posix.relative(directory, url.pathname) + url.search + url.hash : match
    })
    const markdown = ["# " + data.title, data.description, content].filter(Boolean).join("\n\n")
    return { params: { source: id + ".md" }, props: { markdown } }
  })
  const examples = globSync(["examples/**/*.fox", "examples/*.lean", "examples/replay/*.{json,jsonl}", "examples/typescript/*"])
  const library = globSync([
    "Fox/**/*.{g4,lean}",
    "scientific-guide/uncertainty/entitlements/*.{fox,json}",
    "scientific-guide/uncertainty/cold-chain/*.fox",
    "scientific-guide/uncertainty/substitution/**/*.fox",
    "scientific-guide/uncertainty/guards/*.fox",
    "scientific-guide/uncertainty/{allocation,permits,instalments,invoices,quotes,followup,settlement}/*.{fox,json}",
  ], { cwd: ".." })
  return [
    ...pages, { params: { source: "README.md" }, props: pages.find(p => p.params.source === "get-started.md")!.props },
    ...examples.map(source => ({ params: { source }, props: { file: source } })),
    ...library.map(source => ({ params: { source }, props: { file: "../" + source } })),
    { params: { source: "assets/fox.svg" }, props: { file: "src/assets/fox.svg" } },
    { params: { source: "assets/icons-license.txt" }, props: { file: "node_modules/@tabler/icons/LICENSE" } },
  ]
}) satisfies GetStaticPaths

export const GET: APIRoute = ({ props }) => new Response(props.markdown ?? readFileSync(props.file, "utf8"))
