from pathlib import Path
from urllib.parse import urljoin

from mkdocs.plugins import event_priority
from mkdocs.structure.files import File

ROOT = Path(__file__).resolve().parents[1]
SITE_PAGES = {"index.md": "Home", "playground.md": "Playground"}
EXAMPLES = {
    "Refund limit": "limit.vow",
    "AI handoff": "handoff.vow",
    "Refund approval": "refund.vow",
    "AI and human review": "support.vow",
    "Ship a paid order": "replay/orders.vow",
    "Cancel a shipment": "replay/fulfillment.vow",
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


@event_priority(100)
def on_files(files, config):
    patterns = (
        "docs/*.md", "examples/**/*.vow", "examples/*.lean", "examples/replay/*.json",
        "examples/replay/*.jsonl", "spec/Fox.g4", "Fox/**/*.lean", "assets/fox.svg",
    )
    for pattern in patterns:
        for path in ROOT.glob(pattern):
            if path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT):
                files.append(File(path.relative_to(ROOT).as_posix(), str(ROOT),
                                  config.site_dir, config.use_directory_urls))


def on_page_markdown(markdown, page, config, files):
    # Pages in docs/content appear at the site root.
    if "/" not in page.file.src_uri:
        return markdown.replace("](../../", "](")
    return markdown.replace("](../docs/content/", "](../")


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
