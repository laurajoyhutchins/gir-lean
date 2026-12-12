"""Exercise the actual inventory exporter on a small imported environment."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SOURCE = Path(__file__).with_name("StatementInventory.lean")
FIXTURE = """import External
namespace GIR
inductive Tree where
  | leaf : Nat → Tree
private def hidden : Nat := 2
def size : Tree → Nat
  | .leaf n => n + hidden
theorem size_leaf (n : Nat) : size (.leaf n) = n + hidden := rfl
end GIR
namespace UnrelatedNamespace
def ownedByModule : Nat := 3
end UnrelatedNamespace
"""


class StatementInventory(unittest.TestCase):
    def test_imported_environment(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "GIR").mkdir()
            (root / "External.lean").write_text("namespace GIR\ndef excluded : Nat := 1\nend GIR\n")
            (root / "GIR/Probe.lean").write_text(FIXTURE)
            env = dict(os.environ, LEAN_PATH=str(root))
            for module in ("External", "GIR/Probe"):
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            (root / "Inventory.lean").write_text("import GIR.Probe\n" + SOURCE.read_text())
            result = subprocess.run(["lean", "Inventory.lean"], cwd=root, env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            by_name = {row["name"]: row for row in rows}
            self.assertEqual(len(rows), len(by_name))
            self.assertEqual(by_name["GIR.Tree"]["kind"], "inductive")
            self.assertEqual(by_name["GIR.Tree.leaf"]["kind"], "constructor")
            self.assertEqual(by_name["GIR.Tree.rec"]["kind"], "recursor")
            self.assertEqual(by_name["GIR.size_leaf"]["kind"], "theorem")
            self.assertIn("GIR.size", by_name["GIR.size_leaf"]["type"])
            self.assertIn("UnrelatedNamespace.ownedByModule", by_name)
            self.assertNotIn("GIR.excluded", by_name)
            self.assertTrue(all(row["module"] == "GIR.Probe" for row in rows))
            self.assertTrue(any(row["privateName"] and row["name"].endswith(".hidden")
                                for row in rows))


if __name__ == "__main__":
    unittest.main()
