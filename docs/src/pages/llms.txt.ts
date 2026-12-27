import type { APIRoute } from "astro"
import { getCollection } from "astro:content"

export const GET: APIRoute = async ({ site }) => {
  const guides = await getCollection("docs")
  const links = guides.sort((a, b) => a.id.localeCompare(b.id)).map(({ data, id }) =>
    `- [${data.title}](${new URL(id + ".md", site)})`)
  return new Response(["# Vowfox", "", ...links, ""].join("\n"))
}
