"""Static and dependency evidence regressions using real Git fixtures."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from girtools import build, preflight
from lean_verification.replay_cache import Obligations


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.bank = self.root / ".lake/evidence"
        self.calls = []

    def receipts(self, fresh=False):
        return Obligations(directory=self.bank, fresh=fresh)

    def test_input_checks_reuse_independently(self):
        def run(source, tools, fresh=False):
            bank = self.receipts(fresh)
            for name, inputs in (("source-policy", [source, tools]),
                                 ("static:test.py", tools)):
                bank.run_input(name, inputs,
                               lambda name=name: self.calls.append(name) or "passed")
            bank.publish()
            return bank.results
        self.assertEqual(set(run("source", "tools").values()), {"fresh"})
        self.assertEqual(set(run("source", "tools").values()), {"reused"})
        self.assertEqual(run("edited", "tools"),
                         {"source-policy": "fresh", "static:test.py": "reused"})
        self.assertEqual(set(run("edited", "new tools").values()), {"fresh"})
        self.assertEqual(set(run("edited", "new tools", True).values()), {"fresh"})

    def test_source_identity_tracks_actual_lean_inventory(self):
        frozen = self.root / "docs/verification/frozen-acceptance-source-manifest.json"
        frozen.parent.mkdir(parents=True)
        frozen.write_text("{}")
        a = self.root / "A.lean"
        a.write_text("def x := 0")
        first = preflight.source_inputs(self.root)
        (self.root / ".lake").mkdir()
        (self.root / ".lake/generated.lean").write_text("ignored")
        self.assertEqual(first, preflight.source_inputs(self.root))
        a.write_text("def x := 1")
        self.assertNotEqual(first, preflight.source_inputs(self.root))
        a.write_text("def x := 0")
        (self.root / "B.lean").write_text("def y := 0")
        self.assertNotEqual(first, preflight.source_inputs(self.root))

    def test_shared_manifest_projects_and_detects_input_changes(self):
        from girtools.input_manifest import InputManifest
        import os
        import subprocess
        build.git(self.root, "init", "-q")
        for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                     ".gitignore", "docs/verification/frozen-acceptance-source-manifest.json",
                     "A.lean", "scripts/test.py"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(".lake/\n" if name == ".gitignore" else "content")
        from girtools.config import CONFIG_PATH
        (self.root / "gir.toml").write_text(CONFIG_PATH.read_text())
        (self.root / "lean-release-lock.toml").write_text("")
        build.git(self.root, "add", ".")
        actual = subprocess.check_output
        def invoke(args, *a, **kw):
            return "Lean test" if args[0] == "lean" else actual(args, *a, **kw)
        with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}), \
             patch("lean_verification.input_manifest.subprocess.check_output", side_effect=invoke):
            first = InputManifest.capture(self.root)
            first.validate_current()
            with self.assertRaises(TypeError):
                first.files["A.lean"] = "bad"
            (self.root / "A.lean").write_text("edited")
            second = InputManifest.capture(self.root)
            self.assertEqual(first.tool_key, second.tool_key)
            self.assertNotEqual(first.source_key, second.source_key)
            with self.assertRaises(RuntimeError):
                first.validate_current()
            (self.root / "scripts/test.py").write_text("new tooling")
            third = InputManifest.capture(self.root)
            self.assertNotEqual(second.tool_key, third.tool_key)
            (self.root / "B.lean").write_text("new module")
            with self.assertRaises(ValueError):
                InputManifest.capture(self.root)

    def package(self):
        p = self.root / ".lake/packages/example"
        p.mkdir(parents=True)
        build.git(p, "init", "-q")
        build.git(p, "config", "user.name", "test")
        build.git(p, "config", "user.email", "test@example.invalid")
        src = p / "Example.lean"
        src.write_text("def x := 0\n")
        build.git(p, "add", ".")
        build.git(p, "commit", "-qm", "base")
        rev = build.git(p, "rev-parse", "HEAD")
        (self.root / "lake-manifest.json").write_text(json.dumps({
            "packagesDir": ".lake/packages",
            "packages": [{"name": "example", "type": "git", "rev": rev}]}))
        return p, src

    def test_dependency_validation_reuses_only_after_live_probe(self):
        _, src = self.package()
        def run(fresh=False):
            bank = self.receipts(fresh)
            build.check(root=self.root, receipts=bank, context="tools")
            bank.publish()
            return bank.results
        self.assertEqual(run(), {"dependency:example": "fresh"})
        self.assertEqual(run(), {"dependency:example": "reused"})
        src.write_text("def x := 1\n")
        with self.assertRaises(SystemExit):
            run()
        src.write_text("def x := 0\n")
        self.assertEqual(run(), {"dependency:example": "reused"})
        self.assertEqual(run(True), {"dependency:example": "fresh"})

    def test_dependency_wrong_revision_fails_even_with_receipt(self):
        p, src = self.package()
        bank = self.receipts()
        build.check(root=self.root, receipts=bank, context="tools")
        bank.publish()
        src.write_text("def x := 2\n")
        build.git(p, "add", ".")
        build.git(p, "commit", "-qm", "different")
        with self.assertRaises(SystemExit):
            build.check(root=self.root, receipts=self.receipts(), context="tools")

    def test_subprocess_uses_checkout_engine(self):
        from girtools import _ENGINE

        script = self.root / "scripts" / "engine.py"
        script.parent.mkdir()
        script.write_text("import lean_verification\nprint(lean_verification.__file__)\n")
        self.assertEqual(Path(preflight.run_test(self.root, script.name).strip()).resolve(),
                         (_ENGINE / "lean_verification" / "__init__.py").resolve())

    def test_failed_subprocess_logs_output_and_rejects(self):
        from contextlib import redirect_stdout
        from io import StringIO
        import subprocess

        script = self.root / "scripts" / "fail.py"
        script.parent.mkdir()
        script.write_text("import sys\nprint('failure detail', file=sys.stderr)\nsys.exit(3)\n")
        output = StringIO()
        with redirect_stdout(output), self.assertRaises(subprocess.CalledProcessError) as failure:
            preflight.run_test(self.root, script.name)
        self.assertEqual(failure.exception.returncode, 3)
        self.assertIn("failure detail", output.getvalue())

    def test_failed_input_check_does_not_publish(self):
        bank = self.receipts()
        def fail():
            raise RuntimeError("failure")
        with self.assertRaises(RuntimeError):
            bank.run_input("static:test.py", "tools", fail)
        self.assertFalse(self.bank.exists())


if __name__ == "__main__":
    unittest.main()
