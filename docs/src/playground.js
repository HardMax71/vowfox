import { compile, renderReport, withRefundBug } from "./compiler"
import { EditorView, leanState, showDiagnostic, sourceState } from "./editor"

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

function showResults(output, artifacts = {}) {
  renderReport(report, output)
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
  try {
    const result = await compile(action, name, source)
    if (submitted !== revision) return
    status(result.status, result.variant)
    showResults(result.output, result.files)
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
    if (bug === "refunds" || bug === "limit") drafts[index] = withRefundBug(drafts[index])
  }
  openExample()
  run("check")
}
start()
