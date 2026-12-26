import { html, render } from "lit"
import saveAs from "file-saver"
import { elements } from "./elements.ts"
import "@awesome.me/webawesome/dist/components/details/details.js"
import "@awesome.me/webawesome/dist/components/select/select.js"
import "@awesome.me/webawesome/dist/components/split-panel/split-panel.js"
import "@awesome.me/webawesome/dist/components/tab-group/tab-group.js"
import "./playground.css"
import { type Variant, compile, renderReport } from "./compiler.ts"
import { bugExamples, withRefundBug } from "./examples.ts"
import { EditorView, leanState, showDiagnostic, sourceState } from "./editor.ts"

const find = elements(document)
const examples: { name: string, source: string }[] = JSON.parse(find("script", "#examples").textContent)
const selection = find("wa-select", "#example")
const report = find("pre", "#result")
const tabs = find("wa-tab-group")
const files = find("wa-select", "#file")
const check = find("wa-button", "#check")
const preview = find("wa-button", "#preview")
const jump = find("wa-button", "#jump")
// The panes use shadow slots, but both editors live in the document.
const editor = new EditorView({ parent: find("div", "#editor"), root: document })
const lean = new EditorView({ parent: find("div", "#lean"), root: document })
const drafts = examples.map(item => item.source)
let generated: Record<string, string> = {}

let revision = 0

const narrow = matchMedia("(max-width: 48em)")
function resize() { find("wa-split-panel").orientation = narrow.matches ? "vertical" : "horizontal" }
resize()
narrow.addEventListener("change", resize)
if (/Mac|iPhone|iPad/.test(navigator.platform)) find("small", "#check small").textContent = "Cmd + Enter"

function status(text: string, variant: Variant = "neutral") {
  find("wa-badge", "#status").variant = variant
  find("wa-badge", "#status").textContent = text
}

function showFile(name: string) {
  const code = generated[name]
  if (typeof code !== "string") return
  lean.setState(leanState(code))
  find("wa-copy-button", "#copy-lean").value = code
}

function showResults(output: string, artifacts: Record<string, string> = {}) {
  renderReport(report, output)
  generated = artifacts
  const names = Object.keys(artifacts)
  const hasFiles = names.length > 0
  find("wa-tab", "[panel=files]").disabled = !hasFiles
  tabs.active = hasFiles ? "files" : "messages"
  render(names.map(name => html`<wa-option value=${name}>${name}</wa-option>`), files)
  if (hasFiles) {
    files.value = names[0]
    showFile(names[0])
  }
  showDiagnostic(editor, output, jump)
}

function changed(source: string) {
  revision++
  const index = Number(selection.value)
  const item = examples[index]
  drafts[index] = source
  find("wa-copy-button", "#copy-source").value = source
  find("code", "#filename").textContent = item.name + (source === item.source ? "" : " *")
  status("Ready")
  showResults(source === item.source ? "Choose Check to test this example." : "Your changes haven't been checked yet.")
}

function openExample(reset = false) {
  const index = Number(selection.value)
  const source = reset ? examples[index].source : drafts[index]
  editor.setState(sourceState(source, text => queueMicrotask(() => changed(text)), () => run("check")))
  changed(source)
}

async function run(action: "check" | "preview") {
  if (check.loading || preview.loading) return
  const button = action === "check" ? check : preview
  const submitted = revision
  const { name } = examples[Number(selection.value)]
  const source = editor.state.doc.toString()
  check.disabled = preview.disabled = button.loading = true
  status(action === "check" ? "Checking" : "Preparing", "brand")
  showResults("Checking " + name + "…")
  try {
    const result = await compile(action, name, source)
    if (submitted !== revision) return
    status(result.status, result.variant)
    showResults(result.output, result.files)
  } finally {
    check.disabled = preview.disabled = button.loading = false
  }
}

function download(name: string, text: string) {
  saveAs(new Blob([text], { type: "text/plain;charset=utf-8" }), name)
}

check.onclick = () => run("check")
preview.onclick = () => run("preview")
find("wa-button", "#reset").onclick = () => openExample(true)
find("wa-button", "#save-source").onclick = () => download(examples[Number(selection.value)].name, editor.state.doc.toString())
find("wa-button", "#save-lean").onclick = () => download(String(files.value), generated[String(files.value)])
selection.addEventListener("change", () => openExample())
files.addEventListener("change", () => showFile(String(files.value)))

async function start() {
  await selection.updateComplete
  const params = new URLSearchParams(location.search)
  const bug = bugExamples.get(params.get("bug") ?? "")
  const name = bug ?? params.get("example") ?? "limit"
  const index = examples.findIndex(item => item.name === name + ".vow")
  if (index >= 0) {
    selection.value = String(index)
    if (bug) drafts[index] = withRefundBug(drafts[index])
  }
  openExample()
  run("check")
}
start()
