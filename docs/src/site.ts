import "./fonts.css"
import "../theme/assets/system.css"
import "../theme/assets/site.css"
import "@awesome.me/webawesome/dist/components/copy-button/copy-button.js"
import { html, render } from "lit"
import { elements } from "./elements.ts"

function applyScheme(scheme: string) {
  document.body.dataset.mdColorScheme = scheme
  for (const element of document.querySelectorAll(".wa-brand-orange")) {
    element.classList.toggle("wa-dark", scheme === "slate")
    element.classList.toggle("wa-light", scheme === "default")
  }
}
applyScheme(localStorage.getItem("scheme")
  || (matchMedia("(prefers-color-scheme: dark)").matches ? "slate" : "default"))

const find = elements(document)
const moved = document.querySelector("#moved")
if (location.pathname === "/" && location.hash && !document.getElementById(location.hash.slice(1))) {
  location.replace("/get-started/" + location.search + location.hash)
}
if (moved && location.hash) {
  const links: Record<string, string> = JSON.parse(moved.textContent ?? "{}")
  const id = location.hash.slice(1)
  if (Object.hasOwn(links, id)) location.replace(links[id] + location.search + location.hash)
}

find("button", "#palette").onclick = () => {
  const scheme = document.body.dataset.mdColorScheme === "slate" ? "default" : "slate"
  applyScheme(scheme)
  localStorage.setItem("scheme", scheme)
}

const menu = find("button", "#menu")
menu.onclick = () => menu.setAttribute("aria-expanded", String(find("nav", "#sections").classList.toggle("open")))
const current = document.querySelector<HTMLElement>("#sections [aria-current]")
if (current) {
  const nav = find("nav", "#sections")
  nav.scrollTop = current.offsetTop - nav.clientHeight / 2
}

async function makeSearch() {
  const [{ create, insertMultiple, search }, res] = await Promise.all([
    import("@orama/orama"), fetch("/search.json"),
  ])
  const db = create({ schema: { title: "string", body: "string", url: "string" } })
  await insertMultiple(db, await res.json())
  return async (term: string) => {
    const result = await search(db, { term, properties: ["title", "body"], boost: { title: 3 }, limit: 12 })
    return result.hits.map(({ document: item }) => html`<a href=${item.url}>${item.title}<small>${item.body.slice(0, 170)}</small></a>`)
  }
}
let engine: ReturnType<typeof makeSearch> | undefined
const dialog = find("dialog")
const input = find("input", "input[type=search]")
const results = find("div", "#results")
find("button", "#search").onclick = () => {
  dialog.showModal()
  input.select()
}
document.addEventListener("keydown", event => {
  if ((event.ctrlKey || event.metaKey) && event.key === "k") {
    event.preventDefault()
    find("button", "#search").click()
  }
})
input.oninput = async () => {
  const term = input.value.trim()
  if (!term) return render("", results)
  try {
    engine ??= makeSearch()
    const hits = await (await engine)(term)
    if (input.value.trim() === term) render(hits.length ? hits : "No matches", results)
  } catch {
    engine = undefined
    render("Search is unavailable. Try again.", results)
  }
}
results.onclick = () => dialog.close()
