import { globSync } from "node:fs"
import { resolve } from "node:path"
import { getRequestListener } from "@hono/node-server"
import { defineConfig } from "vite"
import { svelte } from "@sveltejs/vite-plugin-svelte"
import { buildPages, pages, downloads } from "./build.ts"
import { playground } from "./server.ts"

buildPages()
export default defineConfig({
  root: pages, appType: "mpa", publicDir: downloads,
  resolve: { alias: { "/src": resolve("src") } },
  server: { port: 8000, fs: { allow: [pages, downloads, resolve("."), resolve("../spec")] } },
  build: {
    outDir: resolve("../target/site"), emptyOutDir: true,
    rolldownOptions: { input: globSync(pages + "/**/*.html") },
  },
  plugins: [svelte({ configFile: resolve("svelte.config.ts") }), {
    name: "vowfox-guides",
    configureServer(server) {
      const api = getRequestListener(playground().fetch)
      server.middlewares.use((req, res, next) => req.url?.startsWith("/api/") ? api(req, res) : next())
      server.watcher.add([".", "../examples", "../Fox", "../spec", "../assets"].map(dir => resolve(dir)))
    },
    hotUpdate({ file }) {
      if (this.environment.name !== "client" || file.startsWith(pages) || file.startsWith(downloads)) return
      if (/\.(md|html|yml|vow|lean|jsonl?|svg|g4)$/.test(file)) buildPages()
    },
  }],
})
