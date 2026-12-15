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
                "lake-manifest.json": "{}",
                "lakefile.lean": """import Lake\nopen Lake DSL\npackage fixture\nlean_lib GIR where\n  leanOptions := #[⟨`warningAsError, true⟩]\nlean_lib GIRTests where\n  leanOptions := #[⟨`warningAsError, true⟩]\nlean_lib OAI where\n  srcDir := "vendor"\n  leanOptions := #[⟨`autoImplicit, false⟩]\nlean_lib AnthropicProbe where\n  srcDir := "vendor/anthropic"\n  roots := #[`ToTuring.A]\n  globs := #[.one `ToTuring.A]\n  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]\n""",
                "GIR.lean": "import GIR.Core\n",
                "GIR/Core.lean": "import ToTuring.A\nimport Mathlib.A\n",
                "GIRTests.lean": "import GIR\n",
                "vendor/OAI.lean": "",
                "vendor/anthropic/ToTuring/A.lean": "import Mathlib.B\n",
            }.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            p = Project(root)
            self.assertEqual(p.modules["ToTuring.A"].owner, "AnthropicProbe")
            self.assertEqual(p.modules["ToTuring.A"].source_root, root / "vendor/anthropic")
            self.assertEqual(p.mathlib_roots(), ["Mathlib.A", "Mathlib.B"])
            self.assertEqual(closure(p.graph(), "GIR"), {"GIR.Core", "ToTuring.A"})
            self.assertEqual(set(p.owned("GIR")), {"GIR", "GIR.Core"})
            self.assertEqual(module_name("GIR/Core.lean"), "GIR.Core")
            self.assertEqual(p.qualification_modules(), p.modules)
            legacy = root / "research/contract/RawCounter.lean"
            legacy.parent.mkdir(parents=True)
            legacy.write_text("import GIR\n")
            with self.assertRaisesRegex(ValueError, "retired research contract source"):
                Project(root)
            legacy.unlink()
            (root / "GIR/Core.lean").write_text("import ToTuring.Missing\n")
            with self.assertRaisesRegex(ValueError, "Missing local dependency"):
                Project(root).graph()


    def test_lake_workspace_projection(self):
        from copy import deepcopy
        from lean_verification.project import Module
        from lean_verification.workspace import ResolvedWorkspace

        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            source = root / "A.lean"
            source.write_text("import Mathlib.A\n")
            original = Module("A", source, root, ("-DwarningAsError=true",),
                              "A", ("Mathlib.A",))
            def check_options(name, owner, options):
                if "-DwarningAsError=true" not in options:
                    raise ValueError("option policy")
            def resolve(workspace):
                return ResolvedWorkspace(root, None, workspace, {"A.lean"},
                                         check_options=check_options)
            row = dict(name="A", library="A", source=str(source),
                       source_root=str(root), imports=["Mathlib.A"],
                       options={"warningAsError": True}, lean_args=[], weak_lean_args=[],
                       plugins=[], dynlibs=[], precompile_imports=False,
                       requires_module_system=False, allow_non_modules=False,
                       allow_import_all=False)
            workspace = dict(libraries=[dict(name="A")], modules=[row])
            resolved = resolve(workspace)
            self.assertEqual(resolved.targets, ("A",))
            self.assertEqual(resolved.qualification_modules(), {"A": original})

            for field, value, error in (
                ("source", str(root / "B.lean"), "source identity mismatch"),
                ("source_root", str(root.parent), "unsupported Lake workspace path"),
                ("options", {}, "option policy"),
                ("plugins", ["native.so"], "unsupported Lake configuration"),
                ("library", "B", "unknown Lake library"),
            ):
                changed = deepcopy(workspace)
                changed["modules"][0][field] = value
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                    resolve(changed)

            for modules, error in (([], "missing Lake qualification sources"),
                                   ([row, row], "ambiguous Lake module")):
                with self.assertRaisesRegex(ValueError, error):
                    resolve(dict(workspace, modules=modules))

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
