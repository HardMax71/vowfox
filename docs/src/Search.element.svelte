<svelte:options customElement={{ tag: "doc-search", shadow: "none" }} />

<script lang="ts">
  import icon from "@tabler/icons/outline/search.svg"
  import "@awesome.me/webawesome/dist/components/icon/icon.js"

  let dialog: HTMLDialogElement
  let term = $state("")
  let engine: ReturnType<typeof load> | undefined

  async function load() {
    const [{ create, insertMultiple, search }, res] = await Promise.all([import("@orama/orama"), fetch("/search.json")])
    const db = create({ schema: { title: "string", body: "string", url: "string" } })
    await insertMultiple(db, await res.json())
    return (term: string) => search(db, { term, properties: ["title", "body"], boost: { title: 3 }, limit: 12 })
  }

  async function query(text: string) {
    engine ??= load().catch(error => { engine = undefined; throw error })
    return (await engine)(text)
  }

  function shortcut(event: KeyboardEvent) {
    if ((event.ctrlKey || event.metaKey) && event.key === "k") {
      event.preventDefault()
      dialog.showModal()
    }
  }
</script>

<svelte:window onkeydown={shortcut} />
<button class="md-header__button" aria-label="Search" onclick={() => dialog.showModal()}><wa-icon src={icon}></wa-icon></button>
<dialog bind:this={dialog} aria-label="Search documentation">
  <form method="dialog">
    <input type="search" bind:value={term} placeholder="Search guides and examples" aria-label="Search" />
    <button>Close</button>
  </form>
  <div id="results" aria-live="polite">
    {#if term.trim()}
      {#await query(term.trim()) then result}
        {#each result.hits as { document: item }}
          <a href={item.url} onclick={() => dialog.close()}>{item.title}<small>{item.body.slice(0, 170)}</small></a>
        {:else}
          No matches
        {/each}
      {:catch}
        Search is unavailable. Try again.
      {/await}
    {/if}
  </div>
</dialog>
