<svelte:options customElement={{ tag: "fox-example", shadow: "none" }} />

<script module lang="ts">
  import { readable } from "svelte/store"

  // Share Starlight's active scheme across Web Awesome and every editor on the page.
  const dark = readable(false, set => {
    const root = document.documentElement
    root.classList.add("wa-brand-orange")
    function syncTheme() {
      const active = root.dataset.theme === "dark"
      root.classList.toggle("wa-dark", active)
      set(active)
    }
    syncTheme()
    const observer = new MutationObserver(syncTheme)
    observer.observe(root, { attributes: true, attributeFilter: ["data-theme"] })
    return () => observer.disconnect()
  })
</script>

<script lang="ts">
  import { onMount, untrack } from "svelte"
  import { on } from "svelte/events"
  import { MediaQuery } from "svelte/reactivity"
  import CodeMirror from "svelte-codemirror-editor"
  import { EditorView } from "@codemirror/view"
  import { nextDiagnostic, setDiagnostics } from "@codemirror/lint"
  import "@awesome.me/webawesome/dist/styles/themes/default.css"
  import "@awesome.me/webawesome/dist/styles/utilities.css"
  import "@awesome.me/webawesome/dist/components/badge/badge.js"
  import "@awesome.me/webawesome/dist/components/button/button.js"
  import "@awesome.me/webawesome/dist/components/copy-button/copy-button.js"
  import "@awesome.me/webawesome/dist/components/icon/icon.js"
  import "@awesome.me/webawesome/dist/components/radio-group/radio-group.js"
  import "@awesome.me/webawesome/dist/components/select/select.js"
  import "@awesome.me/webawesome/dist/components/split-panel/split-panel.js"
  import "@awesome.me/webawesome/dist/components/tab-group/tab-group.js"
  import play from "@tabler/icons/outline/player-play.svg?url"
  import download from "@tabler/icons/outline/download.svg?url"
  import saveAs from "file-saver"
  import grammar from "../../Fox/Syntax/Fox.g4?raw"
  import catalog from "./catalog.json"
  import { compile, diagnostics, reportLines, type Action, type Result } from "./compiler.ts"
  import { colors, foxLanguage, lean } from "./languages.ts"

  let { link = "", label, marker = "" }: { link?: string, label?: string, marker?: string } = $props()
  const initial = untrack(() => link)
  const inline = !!initial
  const params = new URL(initial || location.href, location.href).searchParams
  const bug = params.get("bug")
  const sources = import.meta.glob<string>("../../examples/**/*.vow", { query: "?raw", import: "default", eager: true })
  const samples = catalog.map(({ path, title, bug }) => {
    const source = sources["../../examples/" + path]
    const automatic = bug && source.replace("when amount <", "when amount <=")
    return { title, name: path.split("/").at(-1)!, source, bug, automatic }
  })
  const start = samples.find(e => bug ? e.bug === bug : e.name === params.get("example") + ".vow") ?? samples[0]
  const variants = $derived(start.automatic && (bug || marker.startsWith("when amount <")))
  const drafts = $state(Object.fromEntries(samples.map(e => [e.name, e.source])))
  if (inline && start.automatic) drafts.auto = start.automatic
  if (!inline && start.automatic && bug === start.bug) drafts[start.name] = start.automatic

  const narrow = new MediaQuery("(max-width: 48em)")
  const fox = foxLanguage(grammar)
  // CodeMirror's own centering also scrolls the page around the editor.
  const centerInEditor = EditorView.scrollHandler.of((view, { head }, { y }) => {
    if (y !== "center") return false
    const { top, height } = view.lineBlockAt(head)
    view.scrollDOM.scrollTop = top + height / 2 - view.scrollDOM.clientHeight / 2
    return true
  })
  const theme = $derived([EditorView.darkTheme.of($dark), colors])
  let selected = $state(start.name)
  let auto = $state(inline && bug === start.bug)
  let example = $derived(samples.find(e => e.name === selected)!)
  let id = $derived(auto ? "auto" : selected)
  let original = $derived(auto ? example.automatic ?? example.source : example.source)
  let changed = $derived(drafts[id] !== original)
  let editor = $state.raw<EditorView>()
  let request = $state.raw<{ action: Action, response: Promise<Result> }>()
  let result = $state.raw<Result>()
  let pending = $derived(result ? undefined : request?.action)
  let issues = $derived(editor && result ? diagnostics(editor.state.doc, result.diagnostics) : [])
  let file = $state("")
  let generated = $derived(result?.files[file])
  const shortcut = /Mac|iPhone|iPad/.test(navigator.platform) ? "Cmd" : "Ctrl"

  type ValueChange = { currentTarget: { value: string } }

  // Web Awesome handles keyboard activation on the native button inside its shadow root.
  function onClick(action: () => void) {
    return (button: HTMLElement) => on(button, "click", action)
  }

  $effect(() => {
    if (editor) editor.dispatch(setDiagnostics(editor.state, issues))
  })

  function ready(view: EditorView) {
    editor = view
    if (!inline) return
    const line = start.source.split(marker)[0].split("\n").length
    const anchor = view.state.doc.line(Math.min(line, view.state.doc.lines)).from
    view.dispatch({ selection: { anchor }, effects: EditorView.scrollIntoView(anchor, { y: "center" }) })
  }

  function jump() {
    if (!editor) return
    nextDiagnostic(editor)
    editor.focus()
  }

  function clear() {
    request = undefined
    result = undefined
    file = ""
  }

  async function run(action: Action = "check") {
    if (pending) return
    clear()
    const response = compile(action, selected, drafts[id])
    request = { action, response }
    const report = await response
    if (request?.response !== response) return
    result = report
    file = Object.keys(report.files)[0] ?? ""
  }

  onMount(() => { if (!inline) void run() })
</script>

{#snippet source()}
  {#key id}
    <CodeMirror class="source" bind:value={drafts[id]} nodebounce onchange={clear} onready={ready}
      lineWrapping useTab={false} {theme} extensions={[fox, centerInEditor, EditorView.contentAttributes.of({ "aria-label": "Fox source for " + selected, tabindex: "0" })]}
      keybindings={[{ key: "Mod-Enter", run: () => { void run(); return true } }]} />
  {/key}
{/snippet}

{#snippet check()}
  <wa-button size="s" variant="brand" disabled={!!pending} loading={pending === "check"} {@attach onClick(() => run())}>
    <wa-icon slot="start" src={play}></wa-icon>Check
    {#if !inline && !narrow.current}<small slot="end">{shortcut} + Enter</small>{/if}
  </wa-button>
{/snippet}

{#snippet reset()}
  <wa-button size="s" appearance="plain" disabled={!changed}
    {@attach onClick(() => { drafts[id] = original; clear() })}>Reset</wa-button>
{/snippet}

{#snippet actions(name: string, value: string)}
  <wa-copy-button {value} copy-label={"Copy " + name}></wa-copy-button>
  {#if !inline}
    <wa-button size="s" appearance="plain"
      {@attach onClick(() => saveAs(new Blob([value], { type: "text/plain;charset=utf-8" }), name))}>
      <wa-icon src={download} label={"Download " + name}></wa-icon>
    </wa-button>
  {/if}
{/snippet}

{#snippet status()}
  <wa-badge class="wa-font-size-xs" appearance="filled" variant={result?.variant ?? (pending ? "brand" : "neutral")}>
    {result?.status ?? (pending === "preview" ? "Preparing" : pending ? "Checking" : changed ? "Unchecked" : "Ready")}
  </wa-badge>
{/snippet}

{#snippet report()}
  {#if result}
    <pre class="report" role="group" aria-label="Compiler output">{#each reportLines(result.output) as line}<span class={line.style}>{line.text}</span>{/each}</pre>
    {#if editor && issues.length}
      <wa-button size="s" appearance="outlined" {@attach onClick(jump)}>
        {issues.length === 1 ? "Go to line " + editor.state.doc.lineAt(issues[0].from).number : "Next issue"}
      </wa-button>
    {/if}
  {:else if !inline}
    <p>{pending ? "Checking " + selected + "…" : changed ? "Your changes haven't been checked yet." : "Choose Check to test this example."}</p>
  {/if}
{/snippet}

{#if inline}
  <div class="wa-split wa-gap-xs">
    {#if variants}
      <div class="wa-cluster wa-gap-xs">
        At the limit
        <wa-radio-group class="wa-visually-hidden-label" label="At the limit" orientation="horizontal" size="s"
          value={auto ? "auto" : "review"} onchange={(event: ValueChange) => { auto = event.currentTarget.value === "auto"; clear() }}>
          <wa-radio appearance="button" value="auto">Auto</wa-radio>
          <wa-radio appearance="button" value="review">Review</wa-radio>
        </wa-radio-group>
      </div>
    {:else}
      <strong>{label}</strong>
    {/if}
    <a class="wa-link" target="_blank" rel="noopener" aria-label={"Open original " + label}
      href={auto ? "/playground/?bug=" + example.bug : "/playground/?example=" + selected.slice(0, -4)}>
      <span class="original-label">Open original</span> ↗
    </a>
  </div>
  {@render source()}
  <div class="wa-split wa-gap-xs">
    <div class="wa-cluster wa-gap-xs">{@render check()}{@render reset()}{@render actions(selected, drafts[id])}</div>
    {@render status()}
  </div>
  <small class="wa-caption-xs">Check sends the file to the server. Use sample data only.</small>
  {@render report()}
{:else}
  <div class="wa-split wa-gap-s">
    <div class="wa-cluster wa-gap-xs">
      <wa-select id="example" size="s" class="wa-visually-hidden-label" label="Example" value={selected}
        onchange={(event: ValueChange) => { selected = event.currentTarget.value; clear() }}>
        {#each samples as sample}<wa-option value={sample.name}>{sample.title}</wa-option>{/each}
      </wa-select>
      {@render reset()}
    </div>
    <div class="wa-cluster wa-gap-xs">
      <wa-button size="s" appearance="outlined" disabled={!!pending} loading={pending === "preview"}
        {@attach onClick(() => run("preview"))}>Preview Lean</wa-button>
      {@render check()}
    </div>
  </div>
  <wa-split-panel position="56" orientation={narrow.current ? "vertical" : "horizontal"}>
    <section slot="start">
      <div class="wa-split wa-gap-s bar">
        <code id="filename">{selected}{changed ? " *" : ""}</code>
        {@render actions(selected, drafts[id])}
      </div>
      {@render source()}
    </section>
    <section slot="end">
      <wa-tab-group active={file ? "files" : "messages"}>
        <wa-tab panel="messages">Check result</wa-tab>
        <wa-tab panel="files" disabled={!file}>Lean preview</wa-tab>
        <wa-tab-panel name="messages">
          <div class="wa-split wa-gap-s">
            {@render status()}
            {#if result}<wa-copy-button copy-label="Copy report" value={result.output}></wa-copy-button>{/if}
          </div>
          {@render report()}
        </wa-tab-panel>
        <wa-tab-panel name="files">
          {#if generated && result}
            <div class="wa-cluster wa-gap-xs">
              <wa-select id="file" size="s" class="wa-visually-hidden-label" label="Generated file" value={file}
                onchange={(event: ValueChange) => file = event.currentTarget.value}>
                {#each Object.keys(result.files) as name}<wa-option value={name}>{name}</wa-option>{/each}
              </wa-select>
              {@render actions(file, generated)}
            </div>
            <small>Source recovery passed. <a class="wa-link" href="/docs/verification/generate/#generate-and-recover-a-decision">Check the Lean proof locally</a>.</small>
            <CodeMirror class="lean" value={generated} readonly editable={false} lineWrapping {theme}
              extensions={[lean, EditorView.contentAttributes.of({ "aria-label": "Generated Lean", tabindex: "0" })]} />
          {/if}
        </wa-tab-panel>
      </wa-tab-group>
    </section>
  </wa-split-panel>
{/if}
