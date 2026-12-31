// Index pages and the verification sidebar groups keep their original public paths.
export function publishedPath(entry: string) {
  return entry.replace(/^docs\/verification\/[^/]+\//, "docs/verification/").replace(/\/index\.md$/, ".md")
}

export function resolveGuideLink(page: URL, href: string) {
  if (/^(?:\w+:|#|\/\/)/.test(href)) return
  const url = new URL(href, page)
  // These sources live outside the site. Keep examples and Lean modules downloadable.
  if (/^\/(?:runtime|tests)\//.test(url.pathname) ||
      (url.pathname.startsWith("/scientific-guide/") && url.pathname.endsWith(".md"))) {
    return new URL("https://github.com/HardMax71/vowfox/blob/main" + url.pathname + url.search + url.hash)
  }
  url.pathname = publishedPath(url.pathname.slice(1))
  return url
}
