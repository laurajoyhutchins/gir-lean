"""Regression coverage for the common source inventory and graph."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from girtools.project import Project, imports, module_name
from lean_verification.project import inspect_headers
from lean_verification.graph import closure, reachable, reverse_graph, topological_order


class ProjectTests(unittest.TestCase):
    def test_nested_comments_and_headers(self):
        source = "/- outer /- nested -/ import False -/\nmodule\nprelude\npublic import Mathlib.A\nimport OAI.B -- comment\nnamespace X\n"
        self.assertEqual(list(imports(source)), ["Mathlib.A", "OAI.B"])
        self.assertEqual(list(imports("import /- comment -/ GIR.A\n")), ["GIR.A"])
        with self.assertRaises(ValueError):
            list(imports("import ???\n"))
        rows = inspect_headers({"ordinary": "import GIR.A\n/- trailing -/\n",
                                "documented": "/-! docs -/\nimport GIR.A\n",
                                "module": "module\npublic import GIR.A\n",
                                "body": "import GIR.A\ndef x := 0\n"})
        self.assertTrue(rows["ordinary"]["umbrella"])
        self.assertEqual(rows["documented"]["imports"], [])
        self.assertFalse(rows["documented"]["umbrella"])
        self.assertEqual(rows["module"]["imports"], ["GIR.A"])
        self.assertFalse(rows["module"]["umbrella"])
        self.assertFalse(rows["body"]["umbrella"])

    def test_logical_roots(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, source in {
                "GIR.lean": "import GIR.Core\n",
                "GIR/Core.lean": "import ToTuring.A\nimport Mathlib.A\n",
                "GIRTests.lean": "import GIR\n",
                "vendor/OAI.lean": "",
                "vendor/anthropic/ToTuring/A.lean": "import Mathlib.B\n",
                "research/contract/RawCounter.lean": "import GIR\n",
                "research/contract/OrientationFixtures.lean": "import RawCounter\n",
                "research/contract/ContractChecks.lean": "import OrientationFixtures\n",
                "lakefile.lean": "lean_lib GIRAcceptanceProbe where\n  srcDir := \"research/contract\"\n  roots := #[`RawCounter]\n",
            }.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            p = Project(root)
            self.assertEqual(p.modules["ToTuring.A"].owner, "Anthropic")
            self.assertEqual(p.modules["ToTuring.A"].source_root, root / "vendor/anthropic")
            self.assertEqual(p.modules["RawCounter"].owner, "contract")
            self.assertIn("RawCounter", p.qualification_modules())
            self.assertNotIn("OrientationFixtures", p.qualification_modules())
            self.assertNotIn("ContractChecks", p.qualification_modules())
            self.assertEqual(p.mathlib_roots(), ["Mathlib.A", "Mathlib.B"])
            self.assertEqual(closure(p.graph(), "GIR"), {"GIR.Core", "ToTuring.A"})
            self.assertEqual(set(p.owned("GIR")), {"GIR", "GIR.Core"})
            self.assertEqual(module_name("GIR/Core.lean"), "GIR.Core")
            (root / "GIR/Core.lean").write_text("import ToTuring.Missing\n")
            with self.assertRaisesRegex(ValueError, "Missing local dependency"):
                Project(root).graph()

    def test_graph_prerequisites_and_reverse(self):
        g = {"A": [], "B": ["A"], "C": ["B"]}
        self.assertEqual(topological_order(g), ["A", "B", "C"])
        self.assertEqual(reachable(reverse_graph(g), ["A"]), {"A", "B", "C"})
        with self.assertRaises(ValueError):
            reachable(g, ["missing"])
        with self.assertRaises(ValueError):
            topological_order({"A": ["missing"]})


if __name__ == "__main__":
    unittest.main()
