"""Exercise the native syntax metric against fixed-import source fixtures."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_verification.inspection import TEMPLATE


class StructuralScore(unittest.TestCase):
    def test_same_environment(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = "namespace Demo.Foo\n theorem x (h : True ∧ True) : True := h.left\nend Demo.Foo\n"
            (root / "A.lean").write_text(source, encoding="utf-8")
            (root / "B.lean").write_text(source.replace("h.left", "h.1"), encoding="utf-8")
            (root / "C.lean").write_text("import Lean\n" + source, encoding="utf-8")
            (root / "Broken.lean").write_text("def x := (\n", encoding="utf-8")
            def run(*files):
                return subprocess.run(["lean", "--run", str(TEMPLATE.with_name("StructuralScore.lean")),
                                       *files], cwd=root, env=os.environ,
                                      capture_output=True, text=True)
            result = run("A.lean", "B.lean")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            report = json.loads(result.stdout)
            self.assertTrue(report["parseOnly"])
            scores = [r["score"] for r in report["rows"]]
            self.assertEqual([(s["tokens"], s["parser_tokens"]) for s in scores],
                             [(19, 17), (19, 19)])
            self.assertEqual([s["projection_dots"] for s in scores], [0, 1])
            self.assertEqual([s["commands"] for s in scores], [3, 3])
            self.assertNotIn("raw_heartbeats", scores[0])
            mismatch = run("A.lean", "C.lean")
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn("different or invalid import header", mismatch.stdout + mismatch.stderr)
            invalid = run("A.lean", "Broken.lean")
            self.assertNotEqual(invalid.returncode, 0)


if __name__ == "__main__":
    unittest.main()
