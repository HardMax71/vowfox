import "./theme"
import "@awesome.me/webawesome/dist/components/radio-group/radio-group.js"
import { compile, renderReport, withRefundBug } from "./compiler"
import "./inline.css"

async function mount(panel) {
  const { EditorView, sourceState, showDiagnostic } = await import("./editor")
  const find = selector => panel.querySelector(selector)
  const check = find("[data-check]")
  const reset = find("[data-reset]")
  const jump = find("[data-jump]")
  const copy = find("wa-copy-button")
  const badge = find("wa-badge")
  const report = find(".report")
  const choices = find("wa-radio-group")
  const link = find("a")
  const { name, line } = panel.dataset
  const source = JSON.parse(find("script").textContent)
  const variants = choices ? { review: source, auto: withRefundBug(source) } : { original: source }
  if (choices) {
    await choices.updateComplete
    choices.hidden = false
  }
  const drafts = { ...variants }
  const container = find(".source")
  container.hidden = false
  const editor = new EditorView({ parent: container, root: document })
  let version
  let revision = 0

  function status(text, variant = "neutral") {
    badge.variant = variant
    badge.textContent = text
  }

  function edited(text) {
    revision++
    drafts[version] = text
    copy.value = text
    reset.disabled = text === variants[version]
    report.hidden = true
    if (!jump.hidden) {
      jump.hidden = true
      // CodeMirror cannot dispatch another transaction during an update.
      queueMicrotask(() => showDiagnostic(editor, "", jump))
    }
    status(reset.disabled ? "Ready" : "Unchecked")
  }

  function display(text) {
    editor.setState(sourceState(text, edited, run, "Fox source for " + name))
    const pos = editor.state.doc.line(Math.min(Number(line), editor.state.doc.lines)).from
    editor.dispatch({ selection: { anchor: pos } })
    // Scroll within the editor only. The reader may still be above this example.
    editor.requestMeasure({
      read: view => view.lineBlockAt(view.state.selection.main.head).top - view.scrollDOM.clientHeight / 3,
      write: (top, view) => { view.scrollDOM.scrollTop = top },
    })
    edited(text)
  }

  function select() {
    version = choices?.value || "original"
    if (choices) link.search = version === "auto" ? "?bug=" + choices.dataset.bug : "?example=" + name.slice(0, -4)
    display(drafts[version])
  }

  async function run() {
    if (check.disabled) return
    const submitted = revision
    check.loading = check.disabled = true
    status("Checking", "brand")
    report.hidden = true
    showDiagnostic(editor, "", jump)
    const result = await compile("check", name, drafts[version])
    check.loading = check.disabled = false
    if (submitted !== revision) return
    status(result.status, result.variant)
    renderReport(report, result.output)
    report.hidden = false
    report.scrollTop = 0
    showDiagnostic(editor, result.output, jump)
  }

  if (choices) choices.addEventListener("change", select)
  check.onclick = run
  reset.onclick = () => display(variants[version])
  select()
  find(".actions-row").hidden = false

  // Keep the excerpt in Markdown and when the editor cannot load.
  const excerpt = panel.previousElementSibling
  const snippet = excerpt?.matches(".highlight") && excerpt.querySelector("code")
  const compact = text => text.replace(/\s+/g, "")
  if (snippet && compact(source).includes(compact(snippet.textContent))) excerpt.hidden = true
}

const upcoming = new IntersectionObserver(entries => {
  for (const { target, isIntersecting } of entries) {
    if (!isIntersecting) continue
    upcoming.unobserve(target)
    mount(target).catch(() => {
      // The standalone link is always available, even if an asset failed to load.
      target.querySelector(".source").hidden = true
      target.querySelector("wa-radio-group")?.setAttribute("hidden", "")
    })
  }
}, { rootMargin: "400px" })

for (const panel of document.querySelectorAll(".inline-playground")) upcoming.observe(panel)
