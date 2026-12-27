import { globSync, readFileSync } from "node:fs"
import type { APIRoute, GetStaticPaths } from "astro"
import { getCollection } from "astro:content"

export const getStaticPaths = (async () => {
  const guides = await getCollection("docs")
  const pages = guides.map(({ id, data, body }) => {
    // The public Markdown tree moves docs/content to the site root.
    const depth = id.split("/").length - 1
    const from = id.startsWith("docs/") ? "../".repeat(depth - 1) + "content/" : "../".repeat(depth + 2)
    const content = body?.trimStart().replaceAll("](" + from, "](" + "../".repeat(depth))
    const markdown = ["# " + data.title, data.description, content].filter(Boolean).join("\n\n")
    return { params: { source: id + ".md" }, props: { markdown } }
  })
  const files = globSync(["examples/**/*.vow", "examples/*.lean", "examples/replay/*.{json,jsonl}",
    "spec/Fox.g4", "Fox/**/*.lean", "assets/fox.svg"], { cwd: ".." })
  return [
    ...pages, { params: { source: "README.md" }, props: pages.find(p => p.params.source === "get-started.md")!.props },
    ...files.map(source => ({ params: { source }, props: { file: "../" + source } })),
    ...["inter", "jetbrains-mono", "icons"].map(name => ({
      params: { source: `assets/${name}-license.txt` },
      props: { file: `node_modules/${name === "icons" ? "@tabler" : "@fontsource-variable"}/${name}/LICENSE` },
    })),
  ]
}) satisfies GetStaticPaths

export const GET: APIRoute = ({ props }) => new Response(props.markdown ?? readFileSync(props.file, "utf8"))
