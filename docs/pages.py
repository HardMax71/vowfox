import re
from html import unescape
from pathlib import Path
from urllib.parse import urljoin

from mkdocs.plugins import event_priority
from mkdocs.structure.files import File
from mkdocs.utils import get_relative_url

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ("docs/language", "docs/verification", "docs/semantics")
SITE_PAGES = {"index.md": "Home", "playground.md": "Playground"}
EXAMPLES = {
    "Refund limit": "limit.vow",
    "AI handoff": "handoff.vow",
    "Refund approval": "refund.vow",
    "AI and human review": "support.vow",
    "Ship a paid order": "replay/orders.vow",
    "Shopify cancellation": "replay/fulfillment.vow",
    "Stripe Checkout": "advanced/stripe.vow",
    "Twilio delivery reports": "advanced/twilio.vow",
    "GitHub merge checks": "advanced/github.vow",
    "Amazon S3 thumbnails": "advanced/thumbnails.vow",
    "Pricing policy": "rates/before.vow",
    "Membership plans": "membership.vow",
    "Bounded queue": "queue.vow",
    "Human intervention": "intervention.vow",
    "Two eligible reviewers": "approvals.vow",
    "Duplicate invoices": "billing.vow",
    "Invoice clearance": "replay/invoices.vow",
    "Competing loan offers": "replay/loans.vow",
    "Reviewer invitations": "replay/invitations.vow",
    "One deadline across retries": "deadline.vow",
    "Retries and cancellation": "retry.vow",
    "Drawing revisions": "manufacturing.vow",
    "Bank transfer (partial coverage)": "credit.vow",
    "Budget and undo": "budget.vow",
    "Receipt corrections": "printing.vow",
}


# A standalone playground link with a focus phrase also works as a normal
# Markdown link in the repository and the downloadable guides.
PLAYGROUND = re.compile(
    r'<p><a href="(?P<url>(?:\.\./)*playground/\?(?P<kind>example|bug)=(?P<key>[a-z]+))" '
    r'title="(?P<focus>[^"]+)">(?P<label>[^<]+)</a></p>'
)
REFUNDS = {"refunds": "refund", "limit": "limit"}


def inline_playgrounds(page, config):
    template = config.theme.get_env().get_template("partials/inline-playground.html")

    def render(match):
        key = match["key"]
        broken = match["kind"] == "bug"
        if broken:
            key = REFUNDS.get(key)
        path = next((p for p in EXAMPLES.values() if Path(p).stem == key), None)
        if path is None:
            raise ValueError(f"{page.file.src_uri}: unknown playground example {key}")
        source = (ROOT / "examples" / path).read_text()
        focus = unescape(match["focus"])
        if source.count(focus) != 1:
            raise ValueError(f"{page.file.src_uri}: expected one occurrence of {focus!r} in {path}")
        # Only the refund threshold has two versions to compare.
        bug = next((bug for bug, name in REFUNDS.items() if key == name), None)
        return template.render(
            url=match["url"], label=unescape(match["label"]), name=Path(path).name,
            source=source, line=source.count("\n", 0, source.index(focus)) + 1,
            bug=bug if broken or focus.startswith("when amount <") else None, broken=broken,
        )

    return PLAYGROUND.sub(render, page.content)


@event_priority(100)
def on_files(files, config):
    patterns = (
        "docs/*.md", *(f"{guide}/*.md" for guide in GUIDES),
        "examples/**/*.vow", "examples/*.lean", "examples/replay/*.json",
        "examples/replay/*.jsonl", "spec/Fox.g4", "Fox/**/*.lean", "assets/fox.svg",
    )
    for pattern in patterns:
        for path in ROOT.glob(pattern):
            if path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT):
                files.append(File(path.relative_to(ROOT).as_posix(), str(ROOT),
                                  config.site_dir, config.use_directory_urls))


def on_page_markdown(markdown, page, config, files):
    # docs/content/ maps to the site root. Keep the path inside it intact.
    depth = page.file.src_uri.count("/")
    if page.file.src_dir == config.docs_dir:
        return markdown.replace("](" + "../" * (depth + 2), "](" + "../" * depth)
    return markdown.replace("](" + "../" * (depth - 1) + "content/", "](" + "../" * depth)


def on_nav(nav, config, files):
    sections = {"Start here": [(label, path) for path, label in SITE_PAGES.items()]}
    for page in nav.pages:
        title = page.parent.title if page.parent else "Start here"
        sections.setdefault(title, []).append((page.title, page.file.src_uri))
    lines = [f"# {config.site_name}", "", f"> {config.site_description}"]
    for title, pages in sections.items():
        lines.extend(["", f"## {title}", ""])
        lines.extend(f"- [{label}]({urljoin(config.site_url, path)})" for label, path in pages)
    files.append(File.generated(config, "llms.txt", content="\n".join(lines) + "\n"))


def on_page_context(context, page, config, nav):
    if PLAYGROUND.search(page.content):
        page.content = inline_playgrounds(page, config)
        context["has_playgrounds"] = True
    # Old bookmarks point to headings that now live on child pages.
    if page.file.src_uri.removesuffix(".md") in (*GUIDES, "business-examples"):
        context["moved_sections"] = {
            anchor: get_relative_url(child.url, page.url)
            for child in nav.pages
            if child.url.startswith(page.url) and child != page
            for anchor in child.present_anchor_ids or ()
            if anchor not in (page.present_anchor_ids or ())
        }
    if page in nav.pages or page.file.src_uri in SITE_PAGES:
        # Keep the source paths so links between guides, examples and proofs work in Markdown.
        path = Path(config.site_dir, page.file.src_uri)
        path.parent.mkdir(parents=True, exist_ok=True)
        text = page.markdown
        if page.file.src_uri in SITE_PAGES:
            intro = page.meta.get("description", "")
            text = f"# {page.title}\n\n{intro}\n\n{text}".strip() + "\n"
        path.write_text(text, encoding="utf-8")
        if page.file.src_uri == "get-started.md":
            # Keep the original Markdown URL working for existing readers.
            Path(config.site_dir, "README.md").write_text(text, encoding="utf-8")
        context["markdown_url"] = page.file.src_uri
    if page.file.src_uri == "playground.md":
        context["examples"] = [
            {
                "title": title,
                "name": Path(path).name,
                "source": (ROOT / "examples" / path).read_text(),
            }
            for title, path in EXAMPLES.items()
        ]


def on_serve(server, config, builder):
    from docs.playground import with_api

    server.set_app(with_api(server.get_app()))
    return server
