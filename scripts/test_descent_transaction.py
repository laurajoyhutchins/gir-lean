"""Git isolation and fail-closed policy for exact-alias transactions."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from lean_verification import descent_transaction as tx


def score(n):
    return dict(tokens=n, parser_tokens=n, projection_dots=0, extra_path_units=0,
                internal_nodes=0, synthetic=0, missing=0, commands=1)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class DescentTransaction(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@localhost")
        self.git("config", "commit.gpgsign", "false")
        (self.root / ".gitignore").write_text(".lake/\n")
        self.original = b"import Canon\ndef duplicate (n : Nat) := n + 1 + 2 + 3\n"
        self.edited = b"import Canon\ndef duplicate (n : Nat) := canonical n\n"
        (self.root / "Dup.lean").write_bytes(self.original)
        (self.root / "Canon.lean").write_text("def canonical (n : Nat) := n + 1 + 2 + 3\n")
        self.git("add", ".")
        self.git("commit", "-qm", "baseline")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.prior = self.root / ".lake/evidence"
        self.prior.mkdir(parents=True)
        (self.prior / "sentinel").write_text("unchanged")
        self.package = self.root / ".lake/packages/P/data"
        self.package.parent.mkdir(parents=True)
        self.package.write_text("original")
        start = self.original.index(b"n + 1")
        self.row = dict(status="module-checked", path="Dup.lean", module="Dup",
                        target="duplicate", representative="canonical", before=score(18), after=score(12),
                        sourceSha256=sha(self.original), candidateSha256=sha(self.edited),
                        startByte=start, endByte=len(self.original)-1, replacement="canonical n")
        self.calls = []
        env = patch.dict(os.environ, {"GITHUB_ACTIONS": "false"})
        env.start()
        self.addCleanup(env.stop)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    def qualified(self, checkout, row, bank, prior, output, *, gir):
        data = (checkout / "Dup.lean").read_bytes()
        candidate = data == self.edited
        self.assertEqual(data, self.edited if candidate else self.original)
        self.assertEqual(prior, self.prior)
        self.assertTrue(gir)
        self.assertEqual((prior / "sentinel").read_text(), "unchanged")
        self.assertNotEqual(checkout, self.root)
        if self.calls:
            self.assertEqual(bank, self.calls[0][0])
        self.calls.append((bank, candidate))
        (checkout / ".lake/packages/P/data").write_text("isolated")
        return dict(targetModule="Dup", target="duplicate", representative="canonical",
                    sourceSha256=sha(data), moduleKey="new" if candidate else "old",
                    representativeModule="Canon", representativeKey="canon", externalEnvironment="env",
                    dependencyKeys={"Canon": "canon"}, sourceScore=score(12 if candidate else 18),
                    acceptanceEvidence=False, axioms=[], freshModules=1, reusedModules=1)

    def run_candidate(self, **kwargs):
        return tx.qualify_best(self.root, {"rows": [self.row]}, evidence_from=self.prior, gir=True, **kwargs)

    def assert_unchanged(self):
        self.assertEqual(self.git("rev-parse", "HEAD").strip(), self.base)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertEqual((self.root / "Dup.lean").read_bytes(), self.original)
        self.assertEqual(self.package.read_text(), "original")
        self.assertEqual((self.prior / "sentinel").read_text(), "unchanged")
        self.assertEqual(self.git("worktree", "list", "--porcelain").count("worktree "), 1)

    def test_qualified_patch_and_opt_in_branch(self):
        with patch.object(tx, "_qualify", side_effect=self.qualified):
            result = self.run_candidate(adopt_branch="descent/fixture")
        self.assertEqual(result["status"], "incrementally-qualified-preview")
        self.assertTrue(result["adopted"])
        self.assertFalse(result["standaloneQualification"])
        self.assertEqual([c for _, c in self.calls], [False, True])
        self.assertIn("+def duplicate (n : Nat) := canonical n", result["patch"])
        self.assertEqual(self.git("show", "descent/fixture:Dup.lean").encode(), self.edited)
        self.assert_unchanged()
        with self.assertRaisesRegex(ValueError, "new branch"):
            self.run_candidate(adopt_branch="descent/fixture")

    def test_failed_replay_does_not_adopt(self):
        def reject(*args, **kwargs):
            observation = self.qualified(*args, **kwargs)
            if observation["moduleKey"] == "new":
                raise subprocess.CalledProcessError(1, ["replay"])
            return observation
        with patch.object(tx, "_qualify", side_effect=reject):
            with self.assertRaises(subprocess.CalledProcessError):
                self.run_candidate(adopt_branch="descent/rejected")
        self.assertEqual(self.git("branch", "--list", "descent/rejected"), "")
        self.assert_unchanged()

    def test_qualified_rank_and_dependency_changes_rejected(self):
        for change in ({"sourceScore": score(18)}, {"dependencyKeys": {"Canon": "different"}},
                       {"axioms": ["extra"]}, {"sourceSha256": "wrong"}):
            self.calls.clear()
            def altered(*args, **kwargs):
                observation = self.qualified(*args, **kwargs)
                return {**observation, **change} if observation["moduleKey"] == "new" else observation
            with patch.object(tx, "_qualify", side_effect=altered):
                with self.assertRaises(ValueError):
                    self.run_candidate(adopt_branch="descent/rejected")
            self.assertEqual(self.git("branch", "--list", "descent/rejected"), "")
            self.assert_unchanged()

    def test_stale_edit_rejected_before_replay(self):
        self.row["sourceSha256"] = "wrong"
        with patch.object(tx, "_qualify") as run:
            with self.assertRaisesRegex(ValueError, "changed since preview"):
                self.run_candidate()
        run.assert_not_called()
        self.assert_unchanged()


if __name__ == "__main__":
    unittest.main()
