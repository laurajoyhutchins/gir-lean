"""Real Git ranked transactions with controlled replay outcomes."""
import hashlib
import json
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


class RankedDescent(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        env = patch.dict(os.environ, {"GITHUB_ACTIONS": "false"})
        env.start()
        self.addCleanup(env.stop)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@localhost")
        (self.root / ".gitignore").write_text(".lake/\n")
        (self.root / "Canon.lean").write_text("def canon : Nat := 1\n")
        self.original = b"import Canon\ndef a : Nat := 1\ndef b : Nat := 1\n"
        (self.root / "Target.lean").write_bytes(self.original)
        self.git("add", ".")
        self.git("commit", "-qm", "original")
        self.revision = self.git("rev-parse", "HEAD").strip()
        self.prior = self.root / ".lake/evidence"
        self.prior.mkdir(parents=True)
        self.calls = []
        self.rows = [self.row(n, self.original, 100, end) for n, end in
                     [("lowest", 95), ("best", 60), ("next", 70), ("winner", 80)]]

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True)

    @staticmethod
    def row(name, before, old, new):
        edited = before + ("-- " + name + "\n").encode()
        return dict(kind="exact", target=name, representative="canon", module="Target",
                    path="Target.lean", status="scored-improving", before=score(old),
                    after=score(new), sourceSha256=sha(before), candidateSha256=sha(edited),
                    startByte=0, endByte=len(before), replacement=edited.decode(),
                    acceptanceEvidence=False, affectedQualification="required")

    def observation(self, checkout, row, bank, output):
        data = (checkout / "Target.lean").read_bytes()
        checksum = sha(data)
        is_candidate = checksum == row["candidateSha256"]
        self.assertIn(checksum, (row["sourceSha256"], row["candidateSha256"]))
        self.calls.append((row["target"], is_candidate, bank, output.name))
        return dict(kind="exact", target=row["target"], representative="canon", targetModule="Target",
                    representativeModule="Canon", representativeKey="canon-key", axioms=[],
                    sourceSha256=checksum, sourceKey=checksum, moduleKey=checksum,
                    dependencyKeys={"Canon": "canon-key"}, externalEnvironment="fixed",
                    sourceScore=row["after"] if is_candidate else row["before"], acceptanceEvidence=False)

    def run_ranked(self, replay, *, rows=None, branch="descent/ranked", steps=1):
        report = {"kind": "advisory-source-descent", "scoreOnly": True, "limit": 4,
                  "rows": self.rows if rows is None else rows}
        with patch.object(tx, "_qualify", side_effect=replay):
            return tx.qualify_best(self.root, report, evidence_from=self.prior, adopt_branch=branch,
                                   steps=steps, scope=["Target", "Canon"])

    def assert_clean(self, branch=None):
        self.assertEqual(self.git("rev-parse", "HEAD").strip(), self.revision)
        self.assertEqual((self.root / "Target.lean").read_bytes(), self.original)
        self.assertEqual(self.git("worktree", "list", "--porcelain").count("worktree "), 1)
        self.assertEqual(self.git("status", "--porcelain"), "")
        if branch:
            self.assertEqual(self.git("branch", "--list", branch), "")

    def test_rank_retry_and_stop(self):
        def replay(checkout, row, bank, prior, output, **kwargs):
            self.assertFalse((checkout / ".lake/failed").exists())
            obs = self.observation(checkout, row, bank, output)
            if obs["sourceSha256"] == row["candidateSha256"]:
                if row["target"] == "best":
                    (checkout / ".lake").mkdir(exist_ok=True)
                    (checkout / ".lake/failed").write_text("must be discarded")
                    raise subprocess.CalledProcessError(1, ["fixture-replay"])
                if row["target"] == "next":
                    obs["sourceScore"] = row["before"]
            return obs
        result = self.run_ranked(replay)
        self.assertTrue(result["adopted"])
        self.assertEqual(result["candidate"]["target"], "winner")
        self.assertEqual([(name, phase) for name, phase, *_ in self.calls],
                         [(n, phase) for n in ("best", "next", "winner") for phase in (False, True)])
        self.assertEqual([r["status"] for r in result["rejectedAttempts"]],
                         ["candidate-replay-failed", "qualified-replacement-rejected"])
        self.assertEqual(len({c[2] for c in self.calls}), 1)
        self.assertEqual(len({c[3] for c in self.calls}), 6)
        self.assertEqual(self.git("show", "descent/ranked:Target.lean").encode(), self.original + b"-- winner\n")
        self.assert_clean()

    def test_first_success_skips_lower_ranked(self):
        def replay(checkout, row, bank, prior, output, **kwargs):
            return self.observation(checkout, row, bank, output)
        result = self.run_ranked(replay)
        self.assertEqual(result["candidate"]["target"], "best")
        self.assertEqual(len(self.calls), 2)
        self.assertEqual(result["rejectedAttempts"], [])
        self.assert_clean()

    def test_exhausted_round_does_not_adopt(self):
        def replay(checkout, row, bank, prior, output, **kwargs):
            obs = self.observation(checkout, row, bank, output)
            if obs["sourceSha256"] == row["candidateSha256"]:
                raise subprocess.CalledProcessError(1, ["fixture-replay"])
            return obs
        result = self.run_ranked(replay)
        self.assertEqual(result["status"], "no-qualified-candidate")
        self.assertFalse(result["adopted"])
        self.assertEqual(len(result["rejectedAttempts"]), 4)
        self.assert_clean("descent/ranked")

    def test_bad_observations_and_baseline_failure_abort(self):
        def malformed(checkout, row, bank, prior, output, **kwargs):
            obs = self.observation(checkout, row, bank, output)
            if obs["sourceSha256"] == row["candidateSha256"]:
                obs["dependencyKeys"] = {"Canon": "different"}
            return obs
        with self.assertRaisesRegex(ValueError, "qualification environment changed"):
            self.run_ranked(malformed)
        self.assertEqual(len(self.calls), 2)
        self.assert_clean("descent/ranked")
        def baseline_failure(*args, **kwargs):
            raise subprocess.CalledProcessError(1, ["fixture-replay"])
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_ranked(baseline_failure)
        self.assert_clean("descent/ranked")

    def test_qualified_rediscovery_preserves_ranked_policy(self):
        def replay(checkout, row, bank, prior, output, **kwargs):
            obs = self.observation(checkout, row, bank, output)
            if kwargs.get("discovery"):
                request, destination = kwargs["discovery"]
                self.assertEqual(json.loads(request.read_text()),
                                 {"modules": ["Canon", "Target"], "limit": 4, "scoreOnly": True})
                source = (checkout / "Target.lean").read_bytes()
                destination.write_text(json.dumps(dict(kind="advisory-source-descent", scoreOnly=True,
                    modules=["Canon", "Target"], limit=4, sourceKey=obs["sourceKey"], acceptanceEvidence=False,
                    rows=[self.row("round2", source, 60, 50)])))
            return obs
        result = self.run_ranked(replay, steps=2)
        self.assertEqual([h["candidate"]["target"] for h in result["iterations"]], ["best", "round2"])
        self.assertEqual(len(self.calls), 4)
        self.assertEqual(self.git("show", "descent/ranked:Target.lean").encode(), self.original + b"-- best\n-- round2\n")
        self.assert_clean()


if __name__ == "__main__":
    unittest.main()
