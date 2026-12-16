"""Native Lean scoring and downstream failure through the ranked Git transaction."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lean_verification import descent, descent_transaction as tx


def sha(data):
    return hashlib.sha256(data).hexdigest()


class NativeRankedDescent(unittest.TestCase):
    def test_downstream_failure_falls_back(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True)
            git("init", "-q", "-b", "main")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@localhost")
            (root / ".gitignore").write_text(".lake/\n")
            small = "(n + 100) * (n + 200)"
            medium = small + " + (n + 300) * (n + 400)"
            big = medium + " + (n + 500) * (n + 600)"
            pairs = [("a", "big", big), ("b", "medium", medium), ("c", "small", small)]
            sources = {
                "Canon": "".join(f"def {r} (n : Nat) : Nat := {e}\n" for _, r, e in pairs),
                "Dup": "import Canon\n" + "".join(f"def {n} (n : Nat) : Nat := {e}\n" for n, _, e in pairs),
                "Consumer": (f"import Dup\ntheorem guarded (n : Nat) : a n = {big} := by\n"
                             f"  unfold a\n  guard_target =ₛ ({big} = {big})\n  rfl\n"),
            }
            graph = {"Canon": [], "Dup": ["Canon"], "Consumer": ["Dup"]}
            modules = {n: SimpleNamespace(name=n, path=root / (n + ".lean"),
                                          options=("-DwarningAsError=true",), imports=deps)
                       for n, deps in graph.items()}
            for n, source in sources.items():
                modules[n].path.write_text(source, encoding="utf-8")
            git("add", ".")
            git("commit", "-qm", "original")
            revision = git("rev-parse", "HEAD").strip()
            imports = root / ".lake/discovery"
            env = dict(os.environ, LEAN_PATH=str(imports))
            env.pop("LEAN_VERIFICATION_STRUCTURAL_DIR", None)
            descent.compile_variant(root, env, imports, modules["Canon"], sources["Canon"].encode())
            project = SimpleNamespace(qualification_modules=lambda: modules,
                                      read_source=lambda p: p.read_text(encoding="utf-8"))
            discovery = {"propose": True, "groups": [
                {"members": [{"name": n, "module": "Dup"}, {"name": r, "module": "Canon"}],
                 "proposal": {"kind": "exact-reuse", "replacements": [
                     {"target": n, "replacement": r, "status": "kernel-checked"}]}}
                for n, r, _ in reversed(pairs)]}
            # Fixture supplies the discovery pairs. All scores are native.
            with patch.object(descent, "compile_variant", side_effect=AssertionError("speculative build")):
                report = descent.combined_previews(root, project, discovery, 3,
                                                   search_path=str(imports), score_only=True)
            rows = report["rows"]
            self.assertEqual([r["target"] for r in rows], ["a", "b", "c"])
            self.assertTrue(all(r["status"] == "scored-improving" for r in rows), rows)
            gains = [r["before"]["tokens"] - r["after"]["tokens"] for r in rows]
            self.assertGreater(gains[0], gains[1])
            self.assertGreater(gains[1], gains[2])
            calls, failures = [], []
            prior = root / ".lake/evidence"
            prior.mkdir()

            def replay(checkout, row, bank, evidence, output, **kwargs):
                # Native fixture replay, not the production replay orchestrator.
                self.assertFalse((checkout / ".lake/failed").exists())
                hashes = {n: sha((checkout / (n + ".lean")).read_bytes()) for n in graph}
                candidate = hashes["Dup"] == row["candidateSha256"]
                self.assertIn(hashes["Dup"], (row["sourceSha256"], row["candidateSha256"]))
                calls.append((row["target"], candidate, bank))
                out = output.with_suffix(".compiled")
                out.mkdir()
                qualified_env = dict(env, LEAN_PATH=str(out))
                keys = {}
                for n, deps in graph.items():
                    keys[n] = sha(json.dumps([hashes[n], [keys[d] for d in deps]]).encode())
                    proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o",
                                           str(out / (n + ".olean")), n + ".lean"],
                                          cwd=checkout, env=qualified_env, text=True, capture_output=True)
                    if proc.returncode:
                        self.assertEqual((row["target"], candidate, n), ("a", True, "Consumer"),
                                         proc.stdout + proc.stderr)
                        self.assertIn("but was expected to be", proc.stdout + proc.stderr)
                        self.assertIn("big n =", proc.stdout + proc.stderr)
                        # The rejected edit nevertheless passes native definitional equality.
                        alias = descent.check_alias(checkout, qualified_env, out / "alias-check", "Dup", "a", "big")
                        self.assertEqual(alias["representativeModule"], "Canon")
                        failures.append(n)
                        (checkout / ".lake").mkdir(exist_ok=True)
                        (checkout / ".lake/failed").write_text("discard me")
                        proc.check_returncode()
                alias = descent.check_alias(checkout, qualified_env, out / "alias-check",
                                            "Dup", row["target"], row["representative"])
                score = descent.score_source(checkout, qualified_env, checkout / "Dup.lean")
                return {**alias, "kind": "exact", "target": row["target"],
                        "representative": row["representative"], "representativeKey": keys["Canon"],
                        "moduleKey": keys["Dup"], "dependencyKeys": {"Canon": keys["Canon"]},
                        "externalEnvironment": "fixture", "sourceSha256": hashes["Dup"],
                        "sourceScore": score, "acceptanceEvidence": False}

            with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}), patch.object(tx, "_qualify", side_effect=replay):
                result = tx.qualify_best(root, report, evidence_from=prior, adopt_branch="descent/native-ranked")
            self.assertTrue(result["adopted"])
            self.assertEqual(result["candidate"]["target"], "b")
            self.assertEqual(failures, ["Consumer"])
            self.assertEqual([(n, phase) for n, phase, _ in calls],
                             [("a", False), ("a", True), ("b", False), ("b", True)])
            self.assertEqual(len({bank for _, _, bank in calls}), 1)
            self.assertEqual([r["status"] for r in result["rejectedAttempts"]], ["candidate-replay-failed"])
            self.assertEqual(result["after"]["sourceScore"], rows[1]["after"])
            adopted = git("show", "descent/native-ranked:Dup.lean").encode()
            self.assertEqual(sha(adopted), rows[1]["candidateSha256"])
            self.assertEqual(git("diff", "--name-only", revision, "descent/native-ranked").splitlines(), ["Dup.lean"])
            self.assertEqual(git("rev-parse", "HEAD").strip(), revision)
            self.assertEqual(git("status", "--porcelain"), "")
            self.assertEqual(git("worktree", "list", "--porcelain").count("worktree "), 1)
            self.assertEqual((root / "Dup.lean").read_text(), sources["Dup"])
            print(f"Native ranked gains: {gains}; rejected a, adopted b, skipped c", flush=True)


if __name__ == "__main__":
    unittest.main()
