import { readFileSync } from "node:fs"
import { AxeBuilder } from "@axe-core/playwright"
import { expect, test } from "@playwright/test"

const sitemap = readFileSync("../target/site/sitemap-0.xml", "utf8")

for (const [, path] of sitemap.matchAll(/<loc>https:\/\/[^/]+([^<]+)/g)) {
  test(path, async ({ page }) => {
    await page.goto(path)
    // Expressive Code assigns tab stops in an idle callback. Running axe
    // immediately can keep that callback waiting on long command pages.
    await page.evaluate(async () => { await document.fonts.ready })
    await page.waitForFunction(() => {
      const blocks = document.querySelectorAll<HTMLElement>(".expressive-code pre")
      return Array.from(blocks).every(block => block.scrollWidth <= block.clientWidth || block.tabIndex === 0)
    })

    // The disabled rules only fail on markup from Starlight and Web Awesome.
    const { violations } = await new AxeBuilder({ page })
      .disableRules(["landmark-unique", "label-title-only", "label-content-name-mismatch"]).analyze()
    expect(violations.map(v => `${v.id}: ${v.nodes.map(n => n.target).join(" | ")}`)).toEqual([])
  })
}
