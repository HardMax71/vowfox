"""Render each page's TeX in one KaTeX invocation before MkDocs indexes it."""

import json
import re
import subprocess
from html import unescape
from pathlib import Path

DOCS = Path(__file__).resolve().parent
FORMULA = re.compile(r'<(span|div) class="arithmatex">(.*?)</\1>', re.DOTALL)


def on_page_content(html, page, config, files):
    formulas = [[unescape(tex), tag == "div"] for tag, tex in FORMULA.findall(html)]
    if not formulas:
        return html

    result = subprocess.run(
        ["node", "src/formulas.js"],
        cwd=DOCS,
        input=json.dumps(formulas),
        stdout=subprocess.PIPE,
        encoding="utf-8",
        check=True,
    )
    # Keep the original TeX in the page but omit it from search snippets.
    rendered = iter(json.loads(result.stdout))
    return FORMULA.sub(
        lambda match: next(rendered).replace("<annotation ", '<annotation data-search-exclude="true" '),
        html,
    )
