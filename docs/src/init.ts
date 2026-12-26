document.body.dataset.mdColorScheme = localStorage.getItem("scheme")
  || (matchMedia("(prefers-color-scheme: dark)").matches ? "slate" : "default")
if (document.currentScript?.hasAttribute("data-reload")) {
  new EventSource("/reload").onmessage = () => location.reload()
}
