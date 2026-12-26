import { elements } from "./elements.ts"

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
  document.body.dataset.mdColorScheme = scheme
  localStorage.setItem("scheme", scheme)
}

const menu = find("button", "#menu")
menu.onclick = () => menu.setAttribute("aria-expanded", String(find("nav", "#sections").classList.toggle("open")))
const current = document.querySelector<HTMLElement>("#sections [aria-current]")
if (current) {
  const nav = find("nav", "#sections")
  nav.scrollTop = current.offsetTop - nav.clientHeight / 2
}

for (const block of document.querySelectorAll("pre > code")) {
  const copy = document.createElement("button")
  copy.textContent = "Copy"
  copy.onclick = async () => {
    await navigator.clipboard.writeText(block.textContent ?? "")
    copy.textContent = "Copied"
    setTimeout(() => { copy.textContent = "Copy" }, 1300)
  }
  block.parentElement?.append(copy)
}

async function makeSearch() {
  const [{ create, insertMultiple, search }, res] = await Promise.all([
    import("@orama/orama"), fetch("/search.json"),
  ])
  const db = create({ schema: { title: "string", body: "string", url: "string" } })
  await insertMultiple(db, await res.json())
  return async (term: string) => {
    const result = await search(db, { term, properties: ["title", "body"], boost: { title: 3 }, limit: 12 })
    return result.hits.map(({ document: item }) => {
      const link = document.createElement("a")
      link.href = item.url
      link.textContent = item.title
      const summary = document.createElement("small")
      summary.textContent = item.body.slice(0, 170)
      link.append(summary)
      return link
    })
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
  if (!term) return results.replaceChildren()
  try {
    engine ??= makeSearch()
    const hits = await (await engine)(term)
    if (input.value.trim() === term) results.replaceChildren(...(hits.length ? hits : ["No matches"]))
  } catch {
    engine = undefined
    results.textContent = "Search is unavailable. Try again."
  }
}
results.onclick = () => dialog.close()
