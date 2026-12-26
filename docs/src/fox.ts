export function foxPatterns(grammar: string) {
  const keywords = Array.from(grammar.matchAll(/'([a-z]+)'/g), match => match[1])
  return {
    comment: /\/\/.*/,
    string: /"[^"]*"|@\w+/,
    number: /\d+(\.\d+)?(ms|min|h|s)?/,
    typeName: /[A-Z]\w*/,
    keyword: new RegExp("\\b(" + keywords.join("|") + ")\\b"),
    operator: /->|[<>=|!]+/,
  }
}
