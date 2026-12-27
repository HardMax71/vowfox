// Index pages and the verification sidebar groups keep their original public paths.
export function publishedPath(entry: string) {
  return entry.replace(/^docs\/verification\/[^/]+\//, "docs/verification/").replace(/\/index\.md$/, ".md")
}

export function resolveGuideLink(page: URL, href: string) {
  if (/^(?:\w+:|#|\/\/)/.test(href)) return
  const url = new URL(href, page)
  url.pathname = publishedPath(url.pathname.slice(1))
  return url
}
