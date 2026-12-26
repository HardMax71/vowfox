import { spawn } from "node:child_process"
import { once } from "node:events"
import { constants, existsSync } from "node:fs"
import { access, mkdtempDisposable, open, readdir, readFile, stat, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { serve } from "@hono/node-server"
import { serveStatic } from "@hono/node-server/serve-static"
import { Hono } from "hono"
import { bodyLimit } from "hono/body-limit"
import { HTTPException } from "hono/http-exception"
import { validator } from "hono/validator"
import { z } from "zod"

const root = resolve(import.meta.dirname, "..")
const compiler = resolve(process.env.VOW_BIN ?? join(root, ".lake/build/bin/playground"))
const limit = 1024 * 1024
const path = "/usr/bin:/bin"
const prlimit = "/usr/bin/prlimit"

function reply(status: number, output: string, files: Record<string, string> = {}) {
  return Response.json({ output, files }, {
    status, headers: { "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff" },
  })
}

const submission = z.object({
  action: z.enum(["check", "preview"], { error: "Choose check or preview." }),
  name: z.string().regex(/^[a-zA-Z][a-zA-Z0-9_-]{0,62}\.vow$/, "Use a simple .vow filename.").default("example.vow"),
  source: z.string().refine(s => s.trim() && s.isWellFormed(), "Enter a Fox process first."),
})

async function compile({ action, name, source }: z.infer<typeof submission>) {
  await using temp = await mkdtempDisposable(join(tmpdir(), "vow-"))
  const { path: dir } = temp
  await writeFile(join(dir, name), source)
  await using log = await open(join(dir, "log"), "w+")
  const args = [compiler, action, name]
  if (existsSync(prlimit)) args.unshift(prlimit, "--as=469762048", "--fsize=" + (limit + 1), "--core=0", "--")
  const child = spawn(args[0], args.slice(1), {
    cwd: dir, env: { HOME: dir, PATH: path, LANG: "C.UTF-8" },
    detached: true, stdio: ["ignore", log.fd, log.fd],
  })
  let expired = false
  const timeout = setTimeout(() => {
    expired = true
    // The solver belongs to the same process group as the checker.
    if (child.pid) {
      try { process.kill(-child.pid, "SIGKILL") } catch { child.kill("SIGKILL") }
    }
  }, 15_000)
  const [code] = await once(child, "close").finally(() => clearTimeout(timeout))
  if (expired) return reply(504, "The check exceeded 15 seconds. Try a smaller example or use the CLI.")
  const out = join(dir, "out")
  const names = code === 0 && existsSync(out) ? (await readdir(out)).filter(n => n.endsWith(".lean")).sort() : []
  let size = (await log.stat()).size
  for (const n of names) size += (await stat(join(out, n))).size
  if (size > limit) return reply(413, "Output exceeds 1 MiB. Build this file locally.")
  const output = (await readFile(join(dir, "log"), "utf8")).replaceAll(dir, ".")
  if (code !== 0 && !(code === 1 && output.startsWith("error[")) &&
      !(code === 3 && output.startsWith("inconclusive["))) {
    return reply(500, "The compiler stopped unexpectedly. Try a smaller file or use the CLI.")
  }
  const files: Record<string, string> = {}
  for (const n of names) files[n] = await readFile(join(out, n), "utf8")
  return reply(code === 0 ? 200 : 422, output, files)
}

export function playground(slots = 2) {
  const app = new Hono()
  app.onError(error => error instanceof HTTPException ? reply(error.status, error.message)
    : reply(503, "Cannot start the compiler. Check the server's VOW_BIN setting."))
  app.get("/api/health", async () => {
    try {
      await access(compiler, constants.X_OK)
      await access("/usr/bin/z3", constants.X_OK)
      return reply(200, "Ready")
    } catch {
      return reply(503, "Compiler unavailable.")
    }
  })
  app.use("/api/compile", async (c, next) => {
    const origin = c.req.header("origin")
    const host = c.req.header("host") ?? new URL(c.req.url).host
    if (origin && origin !== new URL(c.req.url).origin && origin !== "https://" + host)
      return reply(403, "Use the Vowfox playground to check this file.")
    if (c.req.method !== "POST" || c.req.header("content-type")?.split(";")[0].trim().toLowerCase() !== "application/json")
      return reply(400, "Send a JSON POST request.")
    await next()
  })
  app.post("/api/compile", bodyLimit({
    maxSize: 96 * 1024, onError: () => reply(413, "Request too large."),
  }), validator("json", body => {
    const result = submission.safeParse(body)
    return result.success ? result.data : reply(400, result.error.issues[0].message)
  }), async c => {
    const request = c.req.valid("json")
    if (Buffer.byteLength(request.source) > 32768)
      return reply(413, "Source exceeds 32 KiB. Try a smaller example or use the CLI.")
    if (!slots) return reply(429, "Both compiler slots are busy. Try again in a few seconds.")
    slots--
    return compile(request).finally(() => { slots++ })
  })
  const site = join(root, "target/site")
  if (existsSync(site)) app.use("*", serveStatic({
    root: site,
    onFound(file, c) {
      if (file.endsWith(".md")) c.header("Content-Type", "text/markdown; charset=utf-8")
      if (/\.(vow|lean|g4|jsonl)$/.test(file)) c.header("Content-Type", "text/plain; charset=utf-8")
      c.header("X-Content-Type-Options", "nosniff")
    },
  }))
  app.notFound(async c => {
    const missing = join(site, "404.html")
    if (existsSync(missing) && c.req.header("accept")?.includes("text/html"))
      return c.html(await readFile(missing, "utf8"), 404)
    return c.text("Not found", 404)
  })
  return app
}

if (import.meta.main) {
  serve({ fetch: playground().fetch, port: Number(process.env.PORT ?? 8080) })
}
