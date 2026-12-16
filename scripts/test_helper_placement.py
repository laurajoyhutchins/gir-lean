"""Check graph-directed placement using actual Lean helper and import data."""
import copy
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from lean_verification.helper_placement import PlacementIndex, cross_module_placements
from lean_verification.inspection import discover


def project_for(graph, libraries=None):
    libraries = libraries or {}
    modules = {n: SimpleNamespace(owner=libraries.get(n, "Fixture"), imports=deps)
               for n, deps in graph.items()}
    return SimpleNamespace(qualification_modules=lambda: modules, graph=lambda _: graph)


class HelperPlacement(unittest.TestCase):
    def test_dependency_and_invalidation_policy(self):
        graph = {"Base": [], "Common": ["Base"], "Left": ["Common"],
                 "Right": ["Common"], "Consumer": ["Left"], "Tail": ["Consumer"],
                 "Side": ["Base"]}
        report = {"modules": sorted(graph), "placementImports": graph}
        index = PlacementIndex(project_for(graph), report)
        required = [{"name": "base", "module": "Base"}]
        members = {"left": "Left", "consumer": "Consumer"}
        row = index.place(members, required)
        self.assertEqual(row["status"], "placement-candidate")
        self.assertEqual(row["host"], "Left")
        self.assertEqual(row["affectedModules"], ["Consumer", "Left", "Tail"])
        self.assertEqual(row["importChanges"], [])
        self.assertEqual([(a["host"], a["affectedModuleCount"]) for a in row["alternatives"]],
                         [("Left", 3), ("Common", 5)])
        sibling = index.place({"left": "Left", "right": "Right"}, required)
        self.assertEqual(sibling["host"], "Common")
        self.assertFalse(sibling["hostIsMember"])
        self.assertEqual(index.place(members, [{"name": "local", "module": "Left"}])["status"],
                         "source-order-required")
        self.assertEqual(index.place(members, [{"name": "unavailable", "module": "Right"}])["status"],
                         "no-existing-host")
        with self.assertRaisesRegex(ValueError, "unresolved"):
            index.place(members, [{"name": "unknown", "module": "Missing"}])
        cross = PlacementIndex(project_for(graph, {"Consumer": "Other"}), report)
        self.assertEqual(cross.place(members, required)["status"], "unsupported")
        stale = copy.deepcopy(report)
        stale["placementImports"]["Consumer"] = ["Common"]
        with self.assertRaisesRegex(ValueError, "imports disagree"):
            PlacementIndex(project_for(graph), stale)

    def test_actual_elaborated_cross_module_proposals(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "Core": "def sharedBase (n : Nat) : Nat := Nat.succ (Nat.succ n)\n",
                "Host": "import Core\nnamespace Demo\ndef alpha (n : Nat) : Nat := sharedBase n + 17\ndef delta (n : Nat) : Nat := sharedBase n * 17\nend Demo\n",
                "Consumer": "import Host\nnamespace Other\ndef beta (x : Nat) : Nat := sharedBase x + 23\nend Other\n",
                "Sibling": "import Core\nnamespace Demo\ndef gamma (n : Nat) : Nat := sharedBase n * 42\nend Demo\n",
            }
            env = dict(os.environ, LEAN_PATH=str(root))
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source)
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
            report = discover(root, sources, propose=True, env=env)
            self.assertIn("Core", report["placementImports"]["Host"])
            self.assertIn("Host", report["placementImports"]["Consumer"])
            self.assertNotIn("Host", report["placementImports"]["Sibling"])
            graph = {"Core": [], "Host": ["Core"], "Consumer": ["Host"], "Sibling": ["Core"],
                     "Tail": ["Consumer"]}
            result = cross_module_placements(project_for(graph), report, 10)
            rows = {frozenset(row["members"]): row for row in result["rows"]}
            direct = rows[frozenset({"Demo.alpha", "Other.beta"})]
            self.assertEqual(direct["status"], "placement-candidate")
            self.assertEqual(direct["host"], "Host")
            self.assertEqual(direct["affectedModules"], ["Consumer", "Host", "Tail"])
            self.assertIn("Core", direct["requiredModules"])
            sibling = rows[frozenset({"Demo.delta", "Demo.gamma"})]
            self.assertEqual(sibling["status"], "source-order-required")
            self.assertEqual(sibling["sourceOrderHosts"], ["Core"])
            self.assertFalse(direct["acceptanceEvidence"])
            self.assertEqual(result, cross_module_placements(project_for(graph), report, 10))
            self.assertEqual(len(cross_module_placements(project_for(graph), report, 1)["rows"]), 1)


if __name__ == "__main__":
    unittest.main()
