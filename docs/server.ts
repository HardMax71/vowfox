import { execFile, type ExecFileException } from "node:child_process"
import { promisify } from "node:util"
import { constants, existsSync } from "node:fs"
import { access, mkdtempDisposable, readFile, writeFile } from "node:fs/promises"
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
const compiler = resolve(process.env.VOWFOX_BIN ?? join(root, ".lake/build/bin/playground"))
const run = promisify(execFile)
const headers = { "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff" }
const reply = (status: number, output: string) =>
  Response.json({ output, files: {}, diagnostics: [] }, { status, headers })

const submission = z.object({
  action: z.enum(["check", "preview"], { error: "Choose check or preview." }),
  name: z.string().regex(/^[a-zA-Z][a-zA-Z0-9_-]{0,62}\.fox$/, "Use a simple .fox filename.").default("example.fox"),
  source: z.string().refine(s => s.trim() && s.isWellFormed(), "Enter a Fox process first."),
})

const position = z.int().positive().nullable()
const diagnostic = z.object({
  severity: z.enum(["error", "inconclusive"]), message: z.string(),
  line: position, column: position, width: position,
})
const report = z.object({ output: z.string().min(1), diagnostics: z.array(diagnostic) })
const result = z.discriminatedUnion("status", [
  report.extend({ status: z.enum(["ok", "partial"]), exitCode: z.literal(0),
    files: z.record(z.string().regex(/^App_[A-Za-z0-9_]+\.lean$/), z.string()).default({}) }),
  report.extend({ status: z.literal("failed"), exitCode: z.literal(1) }),
  report.extend({ status: z.literal("inconclusive"), exitCode: z.literal(3) }),
])
export type CompilerResult = z.output<typeof result>

async function compile({ action, name, source }: z.infer<typeof submission>) {
  await using temp = await mkdtempDisposable(join(tmpdir(), "vowfox-"))
  await writeFile(join(temp.path, name), source)
  // GNU timeout supervises the whole process group, including Z3.
  const args = [compiler, action, name]
  if (existsSync("/usr/bin/prlimit")) args.unshift("/usr/bin/prlimit", "--as=671088640", "--fsize=1048577", "--core=0", "--")
  try {
    const { stdout } = await run("timeout", ["--kill-after=1s", "15s", ...args], {
      cwd: temp.path, maxBuffer: 1024 * 1024,
      // Lean's allocator and each thread's stack reserve 1 GiB by default, and --as counts all of it.
      env: { HOME: temp.path, PATH: "/usr/bin:/bin", LANG: "C.UTF-8", MIMALLOC_ARENA_RESERVE: "64MiB", LEAN_STACK_SIZE_KB: "8192" },
    })
    const parsed = result.safeParse(JSON.parse(stdout))
    if (parsed.success) {
      const data = parsed.data
      return Response.json({ files: {}, ...data }, { status: data.exitCode ? 422 : 200, headers })
    }
  } catch (error) {
    const { code, signal } = error as ExecFileException
    if (code === 124 || signal === "SIGKILL") return reply(504, "The check exceeded 15 seconds. Try a smaller example or use the CLI.")
    if (code === "ERR_CHILD_PROCESS_STDIO_MAXBUFFER") return reply(413, "Output exceeds 1 MiB. Build this file locally.")
    if (code === "ENOENT" || code === 126 || code === 127) throw error
  }
  return reply(500, "The compiler stopped unexpectedly. Try a smaller file or use the CLI.")
}

export function playground(slots = 2) {
  const app = new Hono()
  app.onError(error => error instanceof HTTPException ? reply(error.status, error.message)
    : reply(503, "Cannot start the compiler. Check the server's VOWFOX_BIN setting."))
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
  app.on("GET", ["/sitemap.xml", "/sitemap.xml.gz"], c => c.redirect("/sitemap-index.xml", 301))
  if (existsSync(site)) app.use("*", serveStatic({
    root: site,
    onFound(file, c) {
      if (file.endsWith(".md")) c.header("Content-Type", "text/markdown; charset=utf-8")
      if (/\.(fox|lean|g4|jsonl|ts)$/.test(file)) c.header("Content-Type", "text/plain; charset=utf-8")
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
