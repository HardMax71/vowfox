import { docsSchema } from "@astrojs/starlight/schema"
import { defineCollection } from "astro:content"
import { glob } from "astro/loaders"
import { publishedPath } from "./guidePaths.ts"

export const collections = {
  docs: defineCollection({
    loader: glob({
      base: "./content", pattern: "**/*.md",
      generateId: ({ entry }) => publishedPath(entry).replace(/\.md$/, ""),
    }),
    schema: docsSchema(),
  }),
}
