"""Real-Git tests of the local scheduler; the Lean child is injected."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from girtools.live import LiveVerifier, exclusive, git, stable_capture


class LiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        git(self.root, "init", "-q")
        git(self.root, "config", "user.name", "GIR Test")
        git(self.root, "config", "user.email", "test@example.invalid")
        (self.root / ".gitignore").write_text(".lake/\n")
        self.source = self.root / "A.lean"
        self.source.write_text("theorem a : True := trivial\n")
        git(self.root, "add", ".")
        git(self.root, "commit", "-qm", "base")
        self.calls = []
        self.service = LiveVerifier(self.root, environment={"lean": "test"},
                                    runner=self.fake_verify)

    def fake_verify(self, snapshot, revision, output, log):
        actual = (self.service.workspace / "A.lean").read_bytes()
        self.assertEqual(actual, snapshot.files["A.lean"][1])
        self.calls.append(snapshot.key)
        output.write_text(json.dumps({"revision": revision}))
        log.write_text("test child\n")
        return {"fresh_modules": 1, "reused_modules": 0}

    def test_warm_no_work_and_dirty_snapshot(self):
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertEqual(len(self.calls), 1)
        self.source.write_text("theorem a : True := by trivial\n")
        self.assertEqual(self.service.status()["current_status"], "pending")
        self.assertEqual(self.service.explain()["changed_files"], ["A.lean"])
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertEqual(len(self.calls), 2)
        self.assertIn(b"by trivial", git(self.root, "diff"))
        self.assertEqual(git(self.service.workspace, "status", "--porcelain"), b"")

    def test_edit_during_verification_is_not_current_success(self):
        original = self.service.runner
        def edit(snapshot, revision, output, log):
            self.source.write_text("theorem a : True := by trivial\n")
            return original(snapshot, revision, output, log)
        self.service.runner = edit
        self.assertEqual(self.service.watch(once=True), 1)
        self.assertEqual(self.service.status()["current_status"], "pending")
        self.assertEqual(self.service.explain()["changed_files"], ["A.lean"])
        self.service.runner = original
        self.assertEqual(self.service.watch(once=True), 0)

    def test_failure_and_retry(self):
        def fail(*_):
            raise subprocess.CalledProcessError(1, ["lean"])
        self.service.runner = fail
        self.assertEqual(self.service.watch(once=True), 1)
        self.assertEqual(self.service.status()["current_status"], "failed")
        self.assertIsNone(self.service.status()["last_success"])
        self.service.runner = self.fake_verify
        self.assertEqual(self.service.watch(once=True), 1)
        self.assertEqual(self.service.watch(once=True, retry=True), 0)

    def test_staged_new_file_and_tracked_deletion(self):
        self.assertEqual(self.service.watch(once=True), 0)
        extra = self.root / "B.lean"
        extra.write_text("theorem b : True := trivial\n")
        with self.assertRaises(ValueError):
            self.service.capture()
        git(self.root, "add", "B.lean")
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertTrue((self.service.workspace / "B.lean").is_file())
        extra.unlink()
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertFalse((self.service.workspace / "B.lean").exists())

    def test_exclusive_writer(self):
        with exclusive(self.service.directory / "watch.lock"):
            with self.assertRaises(RuntimeError):
                self.service.watch(once=True)

    def test_missing_or_modified_profile_invalidates_status(self):
        self.assertEqual(self.service.watch(once=True), 0)
        profile = Path(self.service.status()["profile"])
        profile.write_text("altered")
        self.assertEqual(self.service.status()["current_status"], "pending")
        self.assertEqual(self.service.watch(once=True), 0)
        profile.unlink()
        self.assertEqual(self.service.status()["current_status"], "pending")
        self.assertEqual(self.service.watch(once=True), 0)
        self.assertEqual(len(self.calls), 3)

    def test_private_environment_change_invalidates_status(self):
        from unittest.mock import patch
        self.service.require_external = True
        with patch("lean_verification.external.qualified_environment", return_value="one") as check:
            self.assertEqual(self.service.watch(once=True), 0)
            self.assertEqual(self.service.status()["current_status"], "qualified")
            check.return_value = "two"
            self.assertEqual(self.service.status()["current_status"], "pending")
            self.assertEqual(self.service.watch(once=True), 0)
            self.assertEqual(self.service.status()["current_status"], "qualified")
            self.assertEqual(len(self.calls), 2)

    def test_environment_change_invalidates_status(self):
        self.assertEqual(self.service.watch(once=True), 0)
        self.service.environment = {"lean": "different"}
        self.assertEqual(self.service.status()["current_status"], "pending")
        self.assertTrue(self.service.explain()["environment_changed"])


if __name__ == "__main__":
    unittest.main()
