import "@awesome.me/webawesome/dist/components/badge/badge.js"
import "@awesome.me/webawesome/dist/components/button/button.js"
import "@awesome.me/webawesome/dist/components/copy-button/copy-button.js"
import "@awesome.me/webawesome/dist/components/select/select.js"
import "@awesome.me/webawesome/dist/components/split-panel/split-panel.js"
import "@awesome.me/webawesome/dist/components/tab-group/tab-group.js"
import "./playground.css"

function syncTheme() {
  const dark = document.body.dataset.mdColorScheme === "slate"
  for (const group of document.querySelectorAll(".wa-brand-orange")) {
    group.classList.toggle("wa-dark", dark)
    group.classList.toggle("wa-light", !dark)
  }
}

new MutationObserver(syncTheme).observe(document.body, { attributeFilter: ["data-md-color-scheme"] })
syncTheme()
