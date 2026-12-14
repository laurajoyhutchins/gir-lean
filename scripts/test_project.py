"""Regression coverage for the common source inventory and graph."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from girtools.project import Project, imports, module_name
from lean_verification.graph import closure, reachable, reverse_graph, topological_order


class ProjectTests(unittest.TestCase):
    def test_nested_comments_and_headers(self):
        source = "/-! outer /- nested -/ import False -/\nmodule\nprelude\npublic import Mathlib.A\nimport OAI.B -- comment\nnamespace X\n"
        self.assertEqual(list(imports(source)), ["Mathlib.A", "OAI.B"])
        self.assertEqual(list(imports("import /- comment -/ GIR.A\n")), ["GIR.A"])
        with self.assertRaises(ValueError):
            list(imports("import ???\n"))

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


    def test_lake_workspace_projection(self):
        from copy import deepcopy
        from types import SimpleNamespace
        from lean_verification.project import Module
        from lean_verification.workspace import ResolvedWorkspace

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            source = root / "A.lean"
            source.write_text("import Mathlib.A\n")
            original = Module("A", source, root, ("-DwarningAsError=true",),
                              "GIR", ("Mathlib.A",))
            previous = SimpleNamespace(root=root, manifest=None,
                                       qualification_modules=lambda: {"A": original})
            row = dict(name="A", library="A", source=str(source),
                       source_root=str(root), imports=["Init", "Mathlib.A"],
                       options={"warningAsError": True}, lean_args=[], weak_lean_args=[],
                       plugins=[], dynlibs=[], precompile_imports=False,
                       requires_module_system=False, allow_non_modules=False,
                       allow_import_all=False)
            workspace = dict(libraries=[dict(name="A")], modules=[row])
            resolved = ResolvedWorkspace(previous, workspace)
            self.assertEqual(resolved.targets, ("A",))
            self.assertEqual(resolved.qualification_modules(), {"A": original})

            for field, value, error in (
                ("source", str(root / "B.lean"), "source identity mismatch"),
                ("source_root", str(root.parent), "unsupported Lake workspace path"),
                ("imports", ["Init"], "import coverage mismatch"),
                ("options", {}, "option mismatch"),
                ("plugins", ["native.so"], "unsupported Lake configuration"),
                ("library", "B", "unknown Lake library"),
            ):
                changed = deepcopy(workspace)
                changed["modules"][0][field] = value
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                    ResolvedWorkspace(previous, changed)

            for modules, error in (([], "missing Lake qualification modules"),
                                   ([row, row], "ambiguous Lake module")):
                with self.assertRaisesRegex(ValueError, error):
                    ResolvedWorkspace(previous, dict(workspace, modules=modules))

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
