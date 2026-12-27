import { defineConfig, devices } from "@playwright/test"

const port = process.env.PORT ?? "8123"
const url = `http://127.0.0.1:${port}`

export default defineConfig({
  testDir: "tests",
  fullyParallel: true,
  workers: "100%",
  use: { baseURL: url, channel: "chrome" },
  webServer: { command: "node server.ts", url, env: { PORT: port } },
  projects: [
    { name: "desktop", use: { viewport: { width: 1440, height: 900 }, colorScheme: "light" } },
    { name: "phone", use: { ...devices["Pixel 7"], colorScheme: "dark" } },
  ],
})
