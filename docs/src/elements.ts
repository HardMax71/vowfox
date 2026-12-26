export function elements(parent: ParentNode) {
  return <K extends keyof HTMLElementTagNameMap>(tag: K, selector = ""): HTMLElementTagNameMap[K] => {
    const node = parent.querySelector<HTMLElementTagNameMap[K]>(selector || tag)
    if (!node || !node.matches(tag)) throw new Error("Missing " + tag + " " + selector)
    return node
  }
}
