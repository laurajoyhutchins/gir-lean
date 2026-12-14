"""Exercise the actual inventory exporter on a small imported environment."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from girtools.inspection import render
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
            (root / "Inventory.lean").write_text(render("statements", ["GIR.Probe"], ["GIR.Probe"]))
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


    def test_consolidation_across_modules(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "External": "def externalCopy (n : Nat) := n + 1\n",
                "First": """import External
def first (n : Nat) := n + 1
def left (n : Nat) := n + 2
def wrapLeft (n : Nat) := first n
def biggerLeft (n : Nat) := (first n + 17) * (first (n+1) + 23)
def A := Nat
def a : A := Nat.zero
def aliasA : A := a
theorem firstProof (n : Nat) : n = n := rfl
def polyFirst.{u} (α : Type u) (a : α) := a
""",
                "Second": """import First
def second (x : Nat) := x + 1
def right (x : Nat) := x + 3
def wrapRight (x : Nat) := second x
def biggerRight (x : Nat) := (second x + 17) * (second (x+1) + 23)
def B := Bool
def b : B := true
def aliasB : B := b
theorem secondProof (x : Nat) : x = x := Eq.refl x
def polySecond.{v} (β : Type v) (b : β) := b
""",
            }
            env = dict(os.environ, LEAN_PATH=str(root))
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            entry = root / "Discover.lean"
            entry.write_text(render("consolidation", ["First", "Second"],
                                    ["First", "Second"]), encoding="utf-8")
            def collect():
                result = subprocess.run(["lean", entry.name], cwd=root, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            rows = collect()
            self.assertEqual(rows, collect())
            header, *groups = rows
            self.assertEqual(header["kind"], "consolidation-report")
            self.assertTrue(header["advisory"])
            self.assertEqual(header["modules"], ["First", "Second"])
            exact = [{m["name"] for m in g["members"]} for g in groups
                     if g["kind"] == "structural-match"]
            shapes = [{m["name"] for m in g["members"]} for g in groups
                      if g["kind"] == "local-constant-shape"]
            for pair in ({"first", "second"}, {"firstProof", "secondProof"},
                         {"polyFirst", "polySecond"}):
                self.assertTrue(any(pair <= group for group in exact), (pair, exact))
            self.assertFalse(any({"left", "right"} <= group for group in exact))
            self.assertFalse(any({"wrapLeft", "wrapRight"} <= group for group in exact))
            self.assertTrue(any({"wrapLeft", "wrapRight"} <= group for group in shapes))
            self.assertTrue(all(m["module"] in {"First", "Second"}
                                for g in groups for m in g["members"]))
            self.assertFalse(any(m["name"] == "externalCopy"
                                 for g in groups for m in g["members"]))
            first = next(m for g in groups if g["kind"] == "structural-match"
                         for m in g["members"] if m["name"] == "first")
            self.assertGreaterEqual(first["directUsersInScope"], 1)
            entry.write_text(render("consolidation", ["First", "Second"],
                                    ["First", "Second"], typed=True), encoding="utf-8")
            typed_rows = collect()
            self.assertEqual(typed_rows, collect())
            self.assertTrue(typed_rows[0]["typed"])
            def proposal_for(*names):
                return next(g["proposal"] for g in typed_rows[1:]
                            if g["kind"] == "local-constant-shape"
                            and set(names) <= {m["name"] for m in g["members"]})
            small = proposal_for("wrapLeft", "wrapRight")
            self.assertEqual(small["status"], "kernel-checked")
            self.assertLess(small["estimatedBodyNodeSavings"], 0)
            large = proposal_for("biggerLeft", "biggerRight")
            self.assertEqual(large["status"], "kernel-checked")
            self.assertGreater(large["estimatedBodyNodeSavings"], 0)
            self.assertEqual(proposal_for("aliasA", "aliasB")["status"], "not-verified")


if __name__ == "__main__":
    unittest.main()
