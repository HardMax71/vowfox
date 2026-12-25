import { EditorView } from "@codemirror/view"
import { leanState, showDiagnostic, sourceState } from "./editor"

const find = selector => document.querySelector(selector)
const examples = JSON.parse(find("#examples").textContent)
const selection = find("#example")
const report = find("#result")
const tabs = find("wa-tab-group")
const files = find("#file")
const check = find("#check")
const preview = find("#preview")
const jump = find("#jump")
// The panes use shadow slots, but both editors live in the document.
const editor = new EditorView({ parent: find("#editor"), root: document })
const lean = new EditorView({ parent: find("#lean"), root: document })
const drafts = examples.map(item => item.source)
let generated = {}
let running = false
let revision = 0

const narrow = matchMedia("(max-width: 48em)")
function resize() { find("wa-split-panel").orientation = narrow.matches ? "vertical" : "horizontal" }
resize()
narrow.addEventListener("change", resize)
if (/Mac|iPhone|iPad/.test(navigator.platform)) find("#check small").textContent = "Cmd + Enter"

function status(text, variant = "neutral") {
  find("#status").variant = variant
  find("#status").textContent = text
}

function showFile(name) {
  const code = generated[name]
  if (typeof code !== "string") return
  lean.setState(leanState(code))
  find("#copy-lean").value = code
}

function reportLine(line) {
  const span = document.createElement("span")
  if (/^error\[|^ *\| *\^/.test(line)) span.className = "error"
  else if (/^inconclusive\[|^warning:|^partial  /.test(line)) span.className = "warning"
  else if (/^ *-->/.test(line)) span.className = "location"
  else if (/^ok  |^ *= help:/.test(line)) span.className = "success"
  span.textContent = line
  return span
}

function showResults(output, artifacts = {}) {
  report.replaceChildren(...output.split(/(?<=\n)/).map(reportLine))
  generated = artifacts
  const names = Object.keys(artifacts)
  const hasFiles = names.length > 0
  find("wa-tab[panel=files]").disabled = !hasFiles
  tabs.active = hasFiles ? "files" : "messages"
  files.replaceChildren(...names.map(name => {
    const option = document.createElement("wa-option")
    option.textContent = name
    option.value = name
    return option
  }))
  if (hasFiles) {
    files.value = names[0]
    showFile(names[0])
  }
  showDiagnostic(editor, output, jump)
}

function changed(source) {
  revision++
  const item = examples[selection.value]
  drafts[selection.value] = source
  find("#copy-source").value = source
  find("#filename").textContent = item.name + (source === item.source ? "" : " *")
  status("Ready")
  showResults(source === item.source ? "Choose Check to test this example." : "Your changes haven't been checked yet.")
}

function openExample(reset = false) {
  const index = selection.value
  const source = reset ? examples[index].source : drafts[index]
  editor.setState(sourceState(source, text => queueMicrotask(() => changed(text)), () => run("check")))
  changed(source)
}

async function run(action) {
  if (running) return
  const button = action === "check" ? check : preview
  const submitted = revision
  const { name } = examples[selection.value]
  const source = editor.state.doc.toString()
  running = check.disabled = preview.disabled = button.loading = true
  status(action === "check" ? "Checking" : "Preparing", "brand")
  showResults("Checking " + name + "…")
  const start = performance.now()
  try {
    const response = await fetch("/api/compile", {
      method: "POST",
      credentials: "omit",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ action, source, name }),
      signal: AbortSignal.timeout(35000),
    })
    const { output, files } = await response.json()
    if (submitted !== revision) return
    const elapsed = ((performance.now() - start) / 1000).toFixed(2)
    const outcome = action === "preview" ? "Recovered" : "Passed"
    if (response.status === 429 || response.status >= 500) status("Unavailable", "warning")
    else if (output.startsWith("inconclusive")) status("Inconclusive", "warning")
    else if (response.ok && /^warning:/m.test(output)) status("Partial coverage", "warning")
    else status((response.ok ? outcome : "Failed") + " in " + elapsed + "s", response.ok ? "success" : "danger")
    showResults(output, files)
  } catch {
    if (submitted !== revision) return
    status("Unavailable", "danger")
    showResults("Could not reach the compiler. Try again in a few seconds. Your edits are still here.")
  } finally {
    running = check.disabled = preview.disabled = button.loading = false
  }
}

function download(name, text) {
  const link = document.createElement("a")
  link.href = URL.createObjectURL(new Blob([text], { type: "text/plain;charset=utf-8" }))
  link.download = name
  link.click()
  setTimeout(() => URL.revokeObjectURL(link.href), 1000)
}

check.onclick = () => run("check")
preview.onclick = () => run("preview")
find("#reset").onclick = () => openExample(true)
find("#save-source").onclick = () => download(examples[selection.value].name, editor.state.doc.toString())
find("#save-lean").onclick = () => download(files.value, generated[files.value])
selection.addEventListener("change", () => openExample())
files.addEventListener("change", () => showFile(files.value))

async function start() {
  await selection.updateComplete
  const params = new URLSearchParams(location.search)
  const bug = params.get("bug")
  const name = bug === "refunds" ? "refund" : bug === "limit" ? "limit" : params.get("example") || "limit"
  const index = examples.findIndex(item => item.name === name + ".vow")
  if (index >= 0) {
    selection.value = String(index)
    if (bug === "refunds" || bug === "limit") drafts[index] = drafts[index].replace("when amount <", "when amount <=")
  }
  openExample()
  run("check")
}
start()
