import { docsSchema } from "@astrojs/starlight/schema"
import { defineCollection } from "astro:content"
import { glob } from "astro/loaders"

export const collections = {
  docs: defineCollection({
    loader: glob({
      pattern: ["*.md", "{content,language,semantics,verification}/**/*.md"],
      generateId: ({ entry }) => ("docs/" + entry).replace(/^docs\/content\//, "").replace(/\.md$/, ""),
    }),
    schema: docsSchema(),
  }),
}
