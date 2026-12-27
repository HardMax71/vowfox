import type { SvelteConfig } from "@sveltejs/vite-plugin-svelte"

export default {
  compilerOptions: { customElement: ({ filename }) => filename.endsWith(".element.svelte") },
} satisfies SvelteConfig
