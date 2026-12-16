"""Regression of multi-step source descent using real Git and simulated replay."""
import hashlib
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from lean_verification import descent_transaction as tx


def score(n):
    return dict(tokens=n, parser_tokens=n, projection_dots=0, extra_path_units=0,
                internal_nodes=0, synthetic=0, missing=0, commands=1)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Loop(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "fixture")
        self.git("config", "user.email", "fixture@localhost")
        (self.root / ".gitignore").write_text(".lake/\n")
        self.base_source = (b"import Canon\ndef a (n : Nat) := n + 1 + 2 + 3\n"
                            b"def b (n : Nat) := n + 1 + 2 + 3\n")
        self.one_source = self.base_source.replace(b"n + 1 + 2 + 3", b"canonical n", 1)
        self.two_source = self.one_source.replace(b"n + 1 + 2 + 3", b"canonical n", 1)
        (self.root / "Dup.lean").write_bytes(self.base_source)
        (self.root / "Canon.lean").write_text("def canonical (n : Nat) := n + 1 + 2 + 3\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base = self.git("rev-parse", "HEAD").strip()
        self.prior = self.root / ".lake/evidence"
        self.prior.mkdir(parents=True)
        (self.prior / "sentinel").write_text("untouched")
        self.calls = []
        self.fail_second = False
        self.empty = False
        self.bad_report = False
        self.stale_report = False
        env = patch.dict(os.environ, {"GITHUB_ACTIONS": "false"})
        env.start()
        self.addCleanup(env.stop)
        self.first = self.row(self.base_source, self.one_source, "a", 30, 24)
        self.second = self.row(self.one_source, self.two_source, "b", 24, 18)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    def row(self, before, after, name, old, new):
        start = before.index(b"n + 1 + 2 + 3")
        return dict(status="module-checked", path="Dup.lean", module="Dup", target=name,
                    representative="canonical", before=score(old), after=score(new),
                    sourceSha256=sha(before), candidateSha256=sha(after), startByte=start,
                    endByte=start + len(b"n + 1 + 2 + 3"), replacement="canonical n")

    def qualified(self, checkout, row, bank, prior, output, *, gir, discovery=None):
        data = (checkout / "Dup.lean").read_bytes()
        digest = sha(data)
        candidate = digest == row["candidateSha256"]
        self.assertIn(digest, [row["sourceSha256"], row["candidateSha256"]])
        self.assertTrue(gir)
        self.assertEqual(prior, self.prior)
        self.calls.append((bank, row["target"], candidate, discovery is not None))
        if self.fail_second and row["target"] == "b" and candidate:
            raise subprocess.CalledProcessError(1, ["replay"])
        if discovery:
            request, out = discovery
            self.assertEqual(json.loads(request.read_text()), {"modules": ["Canon", "Dup"], "limit": 10})
            self.assertEqual(data, self.one_source)
            out.write_text(json.dumps(dict(kind="advisory-source-descent", acceptanceEvidence=False,
                                           modules=["Dup"] if self.bad_report else ["Canon", "Dup"],
                                           limit=10, sourceKey="stale" if self.stale_report else digest,
                                           rows=[] if self.empty else [self.second])))
        return dict(targetModule="Dup", target=row["target"], representative="canonical",
                    sourceSha256=digest, sourceKey=digest, moduleKey=digest, representativeModule="Canon",
                    representativeKey="canon", externalEnvironment="env", dependencyKeys={"Canon": "canon"},
                    sourceScore=row["after"] if candidate else row["before"], acceptanceEvidence=False, axioms=[])

    def run_loop(self, steps=2, adopt_branch="descent/test"):
        with patch.object(tx, "_qualify", side_effect=self.qualified):
            return tx.qualify_best(self.root, {"rows": [self.first], "limit": 10},
                                   evidence_from=self.prior, gir=True, steps=steps,
                                   scope=["Dup", "Canon"], adopt_branch=adopt_branch)

    def unchanged(self):
        self.assertEqual(self.git("rev-parse", "HEAD").strip(), self.base)
        self.assertEqual((self.root / "Dup.lean").read_bytes(), self.base_source)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertEqual((self.prior / "sentinel").read_text(), "untouched")
        self.assertEqual(self.git("worktree", "list", "--porcelain").count("worktree "), 1)

    def test_two_steps(self):
        result = self.run_loop()
        self.assertEqual(len(result["iterations"]), 2)
        self.assertEqual(result["stopReason"], "step-limit")
        self.assertEqual(len({x[0] for x in self.calls}), 1)
        self.assertEqual([(a, b, c) for _, a, b, c in self.calls],
                         [("a", False, False), ("a", True, True),
                          ("b", False, False), ("b", True, False)])
        self.assertEqual(self.git("show", "descent/test:Dup.lean").encode(), self.two_source)
        self.assertEqual(result["iterations"][0]["candidateCommit"], result["iterations"][1]["baseCommit"])
        self.unchanged()

    def test_early_stop(self):
        self.empty = True
        result = self.run_loop()
        self.assertEqual(len(result["iterations"]), 1)
        self.assertEqual(result["stopReason"], "no-improving-preview")
        self.assertEqual(self.git("show", "descent/test:Dup.lean").encode(), self.one_source)
        self.unchanged()

    def test_failure_second(self):
        self.fail_second = True
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_loop()
        self.assertEqual(self.git("branch", "--list", "descent/test"), "")
        self.unchanged()

    def test_bad_report(self):
        self.bad_report = True
        with self.assertRaisesRegex(ValueError, "rediscovery report"):
            self.run_loop()
        self.assertEqual(self.git("branch", "--list", "descent/test"), "")
        self.unchanged()

    def test_stale_rediscovery(self):
        self.stale_report = True
        with self.assertRaisesRegex(ValueError, "rediscovery report"):
            self.run_loop()
        self.assertEqual(self.git("branch", "--list", "descent/test"), "")
        self.unchanged()

    def test_no_adopt(self):
        result = self.run_loop(adopt_branch=None)
        self.assertFalse(result["adopted"])
        self.assertEqual(self.git("branch", "--list", "descent/test"), "")
        self.unchanged()

    def test_single_step(self):
        result = self.run_loop(steps=1)
        self.assertEqual(len(result["iterations"]), 1)
        self.assertFalse(any(c[-1] for c in self.calls))
        self.unchanged()


if __name__ == "__main__":
    unittest.main()
