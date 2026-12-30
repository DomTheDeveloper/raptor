"""Check repository-relative Markdown links in the shipped documentation."""

from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r'\[[^\]]*\]\(([^\s)]+)\)')


def headings(file):
    for line in file.read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            title = line.lstrip("#").strip().lower()
            yield re.sub(r"[^\w -]", "", title).replace(" ", "-")


def main():
    failures = []
    links = 0
    sources = list(ROOT.glob("*.md"))
    for subdir in ("docs", "examples", "certified", "plugins"):
        sources.extend((ROOT / subdir).rglob("*.md"))
    for source in sorted(sources):
        fenced = False
        for n, line in enumerate(source.read_text(encoding="utf-8").splitlines(), 1):
            if line.lstrip().startswith(("```", "~~~")):
                fenced = not fenced
                continue
            if fenced:
                continue
            for link in LINK.findall(line):
                url = urlsplit(link)
                if url.scheme or url.netloc:
                    continue
                links += 1
                target = (source.parent / unquote(url.path)).resolve() if url.path else source
                if not target.is_relative_to(ROOT) or not target.exists():
                    failures.append((source, n, link))
                elif url.fragment and target.suffix == ".md" and unquote(url.fragment) not in headings(target):
                    failures.append((source, n, link))
    if failures:
        for source, n, link in failures:
            print(f"{source.relative_to(ROOT)}:{n} missing {link}", file=sys.stderr)
        sys.exit(1)
    print(f"PASS {links} local links in {len(sources)} Markdown files.")


if __name__ == "__main__":
    main()
