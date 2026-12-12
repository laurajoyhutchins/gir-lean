"""Exercise the actual audit traversal on a small imported Lean environment."""
from pathlib import Path
import os
import re
import subprocess
import tempfile
import unittest

SOURCE = Path(__file__).with_name("DeclarationClosure.lean")
FIXTURE = """namespace GIR
inductive Tree where
  | leaf : Nat → Tree
  | branch : Tree → Tree → Tree
opaque f : Nat := 1
def count : Tree → Nat
  | .leaf n => n + f
  | .branch a b => count a + count b
theorem count_leaf (n : Nat) : count (.leaf n) = n + f := rfl
theorem proof_only : True := True.intro
theorem relay : True := proof_only
end GIR
"""


class DeclarationClosure(unittest.TestCase):
    def test_imported_environment(self):
        source = SOURCE.read_text()
        source, n = re.subn(r"(?m)^import GIR\.[^\n]+\n(?:import GIR\.[^\n]+\n)*",
                            "import GIR.Probe\n", source)
        self.assertEqual(n, 1)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "GIR").mkdir()
            (root / "GIR/Probe.lean").write_text(FIXTURE)
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-o", "GIR/Probe.olean", "GIR/Probe.lean"],
                           cwd=root, env=env, check=True, capture_output=True)

            def audit(roots):
                body, n = re.subn(r"(?s)private def auditRoots : Array Name := #\[.*?\]",
                                  "private def auditRoots : Array Name := #[" +
                                  ", ".join("`" + name for name in roots) + "]", source)
                self.assertEqual(n, 1)
                (root / "Audit.lean").write_text(body)
                return subprocess.run(["lean", "Audit.lean"], cwd=root, env=env,
                                      capture_output=True, text=True)

            result = audit(["GIR.count_leaf", "GIR.Tree.rec", "GIR.relay"])
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = [line.split("\t") for line in result.stdout.splitlines()]
            self.assertIn(["edge", "GIR.count_leaf", "GIR.count_leaf", "GIR.count"], rows)
            self.assertIn(["external", "GIR.count_leaf", "GIR.f", "OfNat.ofNat"], rows)
            self.assertIn(["edge", "GIR.Tree.rec", "GIR.Tree.rec", "GIR.Tree.branch"], rows)
            self.assertIn(["edge", "GIR.relay", "GIR.relay", "GIR.proof_only"], rows)
            for row in (r for r in rows if r[0] == "summary"):
                nodes = [r[3] for r in rows if r[:2] == ["node", row[1]]]
                external = {r[3] for r in rows if r[:2] == ["external", row[1]]}
                self.assertEqual(len(nodes), len(set(nodes)))
                self.assertEqual(int(row[2]), len(nodes))
                self.assertEqual(int(row[3]), len(external))
                self.assertEqual(row[4], "#[]")
            self.assertEqual(sum(r[0] == "summary" for r in rows), 3)
            missing = audit(["GIR.missing"])
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn("Missing repository audit root", missing.stdout + missing.stderr)


if __name__ == "__main__":
    unittest.main()
