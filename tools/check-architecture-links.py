"""Check local Markdown destinations, without making network requests."""

from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

root = Path(__file__).resolve().parent.parent
# On a clean CI checkout this is the tracked inventory; new docs are also checked
# in a private worktree before staging. Release archives need no Git metadata.
if (root / ".git").exists():
    listing = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=root
    )
    paths = (root / p for p in set(listing.decode().split("\0")) if p.endswith(".md"))
else:
    paths = (p for p in root.rglob("*.md") if ".lake" not in p.relative_to(root).parts)
links = re.compile(r'\]\(([^\s)]+)\)')
anchor = re.compile(r"<a\s+(?:name|id)=[\"']([^\"']+)[\"']")
heading = re.compile(r"^#{1,6}\s+(.+?)\s*#*\s*$")
names = {}

def anchors(path):
    if path not in names:
        seen = set()
        counts = {}
        for line in path.read_text(encoding="utf-8").splitlines():
            seen.update(anchor.findall(line))
            if m := heading.match(line):
                title = re.sub(r"<[^>]+>", "", m[1]).lower().replace(" ", "-")
                raw = re.sub(r"[^\w-]", "", title)
                n = counts.get(raw, 0)
                counts[raw] = n + 1
                seen.add(raw if n == 0 else f"{raw}-{n}")
        names[path] = seen
    return names[path]

count = 0
errors = []
for path in sorted(paths):
    if not path.is_file():
        continue
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        for link in links.findall(line):
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            count += 1
            dest = (path.parent / unquote(url.path)).resolve() if url.path else path
            if not dest.is_relative_to(root) or not dest.exists():
                errors.append(f"{path.relative_to(root)}:{n}: {link} (missing destination)")
            elif url.fragment and dest.suffix == ".md" and unquote(url.fragment) not in anchors(dest):
                errors.append(f"{path.relative_to(root)}:{n}: {link} (missing heading)")
if errors:
    raise SystemExit("\n".join(errors))
print(f"Validated {count} local Markdown destinations.")
