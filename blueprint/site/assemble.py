"""Assemble the public landing page from one rendered blueprint revision."""
import argparse
from pathlib import Path
import re
import shutil
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[2]

def assemble(root: Path, output: Path, revision: str, repository: str) -> None:
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Expected full Git commit SHA")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("Expected GitHub owner/repository")
    pdf = root / "blueprint/print/print.pdf"
    web = root / "blueprint/web"
    graph = sorted(p for p in web.rglob("*dep_graph*.html") if p.stat().st_size)
    required = [pdf, web / "index.html", root / "docs/REVIEW.md",
                root / "CITATION.cff", root / "NOTICE"]
    for item in required:
        if not item.is_file() or not item.stat().st_size:
            raise FileNotFoundError(item)
    if len(graph) != 1:
        raise ValueError(f"Expected exactly one dependency graph, found {graph}")
    output.mkdir(parents=True, exist_ok=False)
    shutil.copy2(pdf, output / "paper.pdf")
    shutil.copytree(web, output / "blueprint")
    replacements = {
        "@GRAPH@": "blueprint/" + quote(graph[0].relative_to(web).as_posix(), safe="/"),
        "@REPO@": f"https://github.com/{repository}",
        "@REV@": revision,
        "@SHORT@": revision[:12],
    }
    html = (root / "blueprint/site/index.html").read_text(encoding="utf-8")
    for key, value in replacements.items():
        html = html.replace(key, value)
    if re.search(r"@[A-Z]+@", html):
        raise ValueError("Unresolved landing-page placeholder")
    (output / "index.html").write_text(html, encoding="utf-8")
    (output / ".nojekyll").touch()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assemble(ROOT, args.output, args.revision, args.repository)
