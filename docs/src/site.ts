import "./fonts.css"
import "../theme/assets/system.css"
import "../theme/assets/site.css"
import "@awesome.me/webawesome/dist/components/copy-button/copy-button.js"
import "./Search.element.svelte"

function applyScheme(scheme: string) {
  document.body.dataset.mdColorScheme = scheme
  document.body.classList.toggle("wa-dark", scheme === "slate")
  document.body.classList.toggle("wa-light", scheme === "default")
}
applyScheme(localStorage.getItem("scheme")
  || (matchMedia("(prefers-color-scheme: dark)").matches ? "slate" : "default"))

document.getElementById("palette")?.addEventListener("click", () => {
  const scheme = document.body.dataset.mdColorScheme === "slate" ? "default" : "slate"
  applyScheme(scheme)
  localStorage.setItem("scheme", scheme)
})

const nav = document.getElementById("sections")!
document.getElementById("menu")?.addEventListener("click", function () {
  this.ariaExpanded = String(nav.classList.toggle("open"))
})
const current = nav.querySelector<HTMLElement>("[aria-current]")
if (current) nav.scrollTop = current.offsetTop - nav.clientHeight / 2

const id = location.hash.slice(1)
if (id && !document.getElementById(id)) {
  const moved = document.getElementById("moved")
  const links: Record<string, string> = JSON.parse(moved?.textContent ?? "{}")
  const target = location.pathname === "/" ? "/get-started/" : Object.hasOwn(links, id) && links[id]
  if (target) location.replace(target + location.search + location.hash)
}
