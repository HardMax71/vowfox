import { serve } from "@hono/node-server"
import { watch } from "chokidar"
import { Hono } from "hono"
import { streamSSE } from "hono/streaming"
import { build } from "./build.ts"
import { playground } from "./server.ts"

build(true)
export const app = new Hono()
const listeners = new Set<() => void>()
app.get("/reload", c => streamSSE(c, async stream => {
  await stream.write(": connected\n\n")
  await new Promise<void>(resolve => {
    listeners.add(resolve)
    stream.onAbort(() => {
      listeners.delete(resolve)
      resolve()
    })
  })
  if (!stream.aborted) await stream.writeSSE({ data: "reload" })
}))
app.route("/", playground())

let pending: NodeJS.Timeout
export const watcher = watch([".", "../Fox", "../spec", "../assets", "../examples"], {
  ignored: /(^|[/\\])(node_modules|\.git)([/\\]|$)/, ignoreInitial: true,
}).on("all", () => {
  clearTimeout(pending)
  pending = setTimeout(() => {
    try {
      build(true)
      listeners.forEach(reload => reload())
      listeners.clear()
    } catch (error) {
      console.error(error)
    }
  }, 100)
})

if (import.meta.main) serve({ fetch: app.fetch, hostname: "127.0.0.1", port: Number(process.env.PORT ?? 8000) },
  ({ port }) => console.log(`Listening on http://127.0.0.1:${port}`))
