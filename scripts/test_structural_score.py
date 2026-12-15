"""Exercise the native syntax metric against fixed-import source fixtures."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from lean_verification.inspection import TEMPLATE
from lean_verification import structural
from lean_verification.scoring_session import ScoringSession


class StructuralScore(unittest.TestCase):
    @unittest.skipUnless(sys.platform.startswith("linux"), "native plugin requires Linux")
    def test_standard_compilation_observation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
            env = dict(os.environ)
            env.pop(structural.ENV, None)
            options, reports = structural.prepare(root / "plugin", sysroot, env)
            source = root / "A.lean"
            source.write_text("namespace Demo.Foo\n theorem x (h : True ∧ True) : True := h.left\nend Demo.Foo\n")
            subprocess.run(["lean", "-o", "plain.olean", "A.lean"], cwd=root, env=env, check=True)
            observed_env = dict(env, **{structural.ENV: str(reports)})
            subprocess.run(["lean", *options, "-o", "measured.olean", "A.lean"],
                           cwd=root, env=observed_env, check=True)
            self.assertEqual((root / "plain.olean").read_bytes(), (root / "measured.olean").read_bytes())
            # A locally introduced parser extension must be understood by the
            # live frontend; no fixed-parser replay is involved.
            (root / "LocalSyntax.lean").write_text(
                'syntax "fortyTwo" : term\nmacro_rules | `(fortyTwo) => `(42)\ndef x : Nat := fortyTwo\n')
            subprocess.run(["lean", *options, "-o", "LocalSyntax.olean", "LocalSyntax.lean"],
                           cwd=root, env=observed_env, check=True)
            order = ["A", "LocalSyntax", "Cached"]
            keys = dict.fromkeys(order, "test-key")
            graph = {name: [] for name in order}
            report = structural.collect(reports, order, order[:2], keys, graph, "test-environment")
            self.assertFalse(report["complete"])
            self.assertFalse(report["acceptance_evidence"])
            self.assertEqual(report["heartbeats"], "unmeasured")
            self.assertEqual(report["modules"]["Cached"]["status"], "reused-unmeasured")
            self.assertNotIn("score", report["modules"]["Cached"])
            self.assertEqual(report["measured_totals"]["tokens"], 38)
            self.assertEqual(report["modules"]["A"]["score"]["parser_tokens"], 17)
            with self.assertRaises(FileNotFoundError):
                structural.collect(reports, order, order, keys, graph, "test-environment")
            cache_only = structural.collect(None, order, [], keys, graph, "test-environment")
            self.assertFalse(cache_only["complete"])
            self.assertEqual(cache_only["measured_totals"]["commands"], 0)
            (root / "Broken.lean").write_text("def broken : Nat := true\n")
            failed = subprocess.run(["lean", *options, "-o", "Broken.olean", "Broken.lean"],
                                    cwd=root, env=observed_env, capture_output=True, text=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertFalse((root / "Broken.olean").exists())

    def test_same_environment(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = "namespace Demo.Foo\n theorem x (h : True ∧ True) : True := h.left\nend Demo.Foo\n"
            (root / "A.lean").write_text(source, encoding="utf-8")
            (root / "B.lean").write_text(source.replace("h.left", "h.1"), encoding="utf-8")
            (root / "C.lean").write_text("import Lean\n" + source, encoding="utf-8")
            (root / "Broken.lean").write_text("def x := (\n", encoding="utf-8")
            def run(*files):
                return subprocess.run(["lean", "--run", str(TEMPLATE.with_name("StructuralScore.lean")),
                                       *files], cwd=root, env=os.environ,
                                      capture_output=True, text=True)
            result = run("A.lean", "B.lean")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            report = json.loads(result.stdout)
            self.assertTrue(report["parseOnly"])
            scores = [r["score"] for r in report["rows"]]
            self.assertEqual([(s["tokens"], s["parser_tokens"]) for s in scores],
                             [(19, 17), (19, 19)])
            self.assertEqual([s["projection_dots"] for s in scores], [0, 1])
            self.assertEqual([s["commands"] for s in scores], [3, 3])
            self.assertNotIn("raw_heartbeats", scores[0])
            mismatch = run("A.lean", "C.lean")
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn("different or invalid import header", mismatch.stdout + mismatch.stderr)
            invalid = run("A.lean", "Broken.lean")
            self.assertNotEqual(invalid.returncode, 0)


    def test_demand_vocabulary_matches_eager(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "StructuralScore.lean"
            source.write_bytes(TEMPLATE.with_name(source.name).read_bytes())
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), os.environ.get("LEAN_PATH", "")]))
            env.pop(structural.ENV, None)
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", "StructuralScore.olean", source.name],
                           cwd=root, env=env, check=True, capture_output=True, text=True)
            fixture = Path(__file__).resolve().parent / "fixtures/StructuralVocabulary.lean"
            result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", str(fixture)],
                                    cwd=root, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("exact vocabulary and score differential passed", result.stdout)



    def test_scoped_scoring_session(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "A.lean").write_text("def a (n : Nat) := Nat.succ n\n")
            (root / "B.lean").write_text("import Lean\ndef a (n : Nat) := Nat.succ n\n")
            with ScoringSession(root, str(root)) as session:
                first = session.request("A", "A.lean")
                worker = session.process
                self.assertEqual(session.request("A", "A.lean"), first)
                self.assertIs(session.process, worker)
                with self.assertRaisesRegex(ValueError, "import header changed"):
                    session.request("A", "B.lean")
                self.assertIsNone(session.process)
                self.assertIsNotNone(worker.poll())
                self.assertEqual(session.request("A", "A.lean"), first)
                self.assertIsNot(session.process, worker)
            self.assertIsNone(session.process)



if __name__ == "__main__":
    unittest.main()
