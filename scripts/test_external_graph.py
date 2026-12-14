"""External closure regression tests and an opt-in actual Lean fixture."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from girtools.external_graph import module_identities, scoped_identities
from girtools.replay_cache import file_hash


class ExternalGraphTests(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.pkg = self.root / ".lake/packages/p/.lake/build/lib/lean"
        self.pkg.mkdir(parents=True)
        self.core = self.root / "core"
        self.core.mkdir()
        (self.core / "Init.olean").touch()
        helper = self.root / "scripts/girtools/lean/ExternalImports.lean"
        helper.parent.mkdir(parents=True)
        helper.write_text("test driver")
        self.data = {"context": "pinned", "artifacts": {}}
        self.imports = {"A": ["Init"], "B": ["A"], "C": ["Init"]}
        self.calls = []
        for name in self.imports:
            self.put(name, ".olean", name)

    def put(self, name, part, value):
        path = self.pkg / (name.replace(".", "/") + part)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value)
        key = path.relative_to(self.root / ".lake/packages").as_posix()
        self.data["artifacts"][key] = {"sha256": file_hash(path)}

    def read(self, root, names, search):
        self.calls.extend(names)
        return {name: (self.pkg / (name.replace(".", "/") + ".olean"),
                       self.imports[name]) for name in names}

    def keys(self, roots=("B", "C")):
        keys, headers, count = module_identities(
            self.root, self.data, list(roots), [self.pkg], self.core, reader=self.read)
        self.data["headers"] = headers
        return keys

    def test_independent_closures_and_cached_headers(self):
        first = self.keys()
        self.assertCountEqual(self.calls, ["A", "B", "C"])
        self.calls.clear()
        self.assertEqual(self.keys(), first)
        self.assertEqual(self.calls, [])
        self.put("A", ".olean", "new-A")
        after = self.keys()
        self.assertNotEqual(first["B"], after["B"])
        self.assertEqual(first["C"], after["C"])
        self.assertEqual(self.calls, ["A"])

    def test_added_root_keeps_existing_keys(self):
        first = self.keys()
        self.imports["D"] = ["C"]
        self.put("D", ".olean", "D")
        after = self.keys(("B", "C", "D"))
        self.assertEqual({n: after[n] for n in first}, first)

    def test_split_ir_and_shared_native(self):
        first = self.keys()
        self.put("A", ".ir.sig", "signature")
        self.put("A", ".ir", "ir")
        second = self.keys()
        self.assertNotEqual(first["B"], second["B"])
        self.assertEqual(first["C"], second["C"])
        self.data["artifacts"]["p/.lake/build/lib/libplugin.so"] = {"sha256": "changed"}
        third = self.keys()
        self.assertTrue(all(second[n] != third[n] for n in second))

    def test_unresolved_and_wrong_provider_fail_closed(self):
        self.imports["A"] = ["Missing"]
        with self.assertRaises(ValueError):
            self.keys()
        self.imports["A"] = ["Init"]
        def wrong(root, names, search):
            return {n: (self.root / "wrong.olean", []) for n in names}
        with self.assertRaises(ValueError):
            module_identities(self.root, self.data, ["A"], [self.pkg], self.core, reader=wrong)

    def test_incomplete_graph_falls_back(self):
        prep = SimpleNamespace(roots=["B", "C"], data=self.data, result={})
        with patch("girtools.external_graph.module_identities", side_effect=ValueError("missing")):
            keys = scoped_identities(self.root, prep, [self.pkg], self.core, ["package:p"])
        self.assertEqual(keys["B"], keys["C"])
        self.assertEqual(prep.result["identity_mode"], "whole-environment")

    def test_prefix_resolution_does_not_skip_first_provider(self):
        shadow = self.root / ".lake/packages/q/.lake/build/lib/lean"
        (shadow / "A").mkdir(parents=True)
        with self.assertRaises(ValueError):
            module_identities(self.root, self.data, ["A"], [shadow, self.pkg],
                              self.core, reader=self.read)


@unittest.skipUnless(os.environ.get("GIR_TEST_REAL_EXTERNAL") == "1", "real Lean smoke opt-in")
class RealExternalGraph(unittest.TestCase):
    def test_compiled_header_and_ir(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / ".lake/packages/p/.lake/build/lib/lean"
            pkg.mkdir(parents=True)
            helper = root / "scripts/girtools/lean/ExternalImports.lean"
            helper.parent.mkdir(parents=True)
            shutil.copyfile(Path(__file__).parent / "girtools/lean/ExternalImports.lean", helper)
            env = dict(os.environ, LEAN_PATH=str(pkg))
            for name, source in (("A", "module\npublic def x : Nat := 1\n"),
                                 ("B", "module\npublic import A\npublic def y := x + 1\n"),
                                 ("C", "module\npublic def z : Nat := 3\n")):
                path = root / (name + ".lean")
                path.write_text(source)
                subprocess.run(["lean", "--root=" + str(root), "-o", str(pkg / (name + ".olean")),
                                str(path)], cwd=root, env=env, check=True)
            core = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean"
            data = {"context": "test", "artifacts": {
                p.relative_to(root / ".lake/packages").as_posix(): {"sha256": file_hash(p)}
                for p in pkg.iterdir() if p.is_file()}}
            first, headers, count = module_identities(root, data, ["B", "C"], [pkg], core)
            self.assertEqual(count, 3)
            data["headers"] = headers
            data["artifacts"]["p/.lake/build/lib/lean/A.olean"]["sha256"] = "changed"
            second, _, _ = module_identities(root, data, ["B", "C"], [pkg], core)
            self.assertNotEqual(first["B"], second["B"])
            self.assertEqual(first["C"], second["C"])


if __name__ == "__main__":
    unittest.main()
