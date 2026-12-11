"""Focused tests for assembling a revision-pinned research site."""
import tempfile
import unittest
from pathlib import Path

from assemble import assemble

TEMPLATE = Path(__file__).with_name("index.html")
REV = "0123456789abcdef0123456789abcdef01234567"
REPO = "laurajoyhutchins/gir-lean"

class SiteTests(unittest.TestCase):
    def test_site_links_and_assets(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = {
                "blueprint/print/print.pdf": b"%PDF-1.4\n",
                "blueprint/web/index.html": b"<html>Blueprint</html>",
                "blueprint/web/dep_graph_document.html": b"<html>Graph</html>",
                "docs/REVIEW.md": b"Review",
                "CITATION.cff": b"Citation",
                "NOTICE": b"Notice",
                "blueprint/site/index.html": TEMPLATE.read_bytes(),
            }
            for name, data in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            output = root / "site"
            assemble(root, output, REV, REPO)
            page = (output / "index.html").read_text(encoding="utf-8")
            self.assertIn('href="paper.pdf"', page)
            self.assertIn('href="blueprint/dep_graph_document.html"', page)
            self.assertIn(f'href="https://github.com/{REPO}/blob/{REV}/docs/REVIEW.md"', page)
            self.assertIn(f'href="https://github.com/{REPO}/tree/{REV}"', page)
            self.assertEqual((output / "paper.pdf").read_bytes(), files["blueprint/print/print.pdf"])
            self.assertTrue((output / "blueprint/dep_graph_document.html").is_file())
            self.assertTrue((output / ".nojekyll").is_file())
            self.assertNotIn("@REV@", page)
            (root / "blueprint/web/second_dep_graph.html").write_text("duplicate")
            with self.assertRaises(ValueError):
                assemble(root, root / "duplicate", REV, REPO)
            (root / "blueprint/web/second_dep_graph.html").unlink()
            (root / "blueprint/print/print.pdf").unlink()
            with self.assertRaises(FileNotFoundError):
                assemble(root, root / "missing", REV, REPO)

if __name__ == "__main__":
    unittest.main()
