"""Exercise cross-module discovery, source generation and one atomic transaction."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lean_verification import descent_transaction as tx, replacement
from lean_verification.descent import compile_variant
from lean_verification.graph import topological_order
from lean_verification.helper_descent import helper_previews
from lean_verification.inspection import discover


def sha(data):
    return hashlib.sha256(data).hexdigest()


class BundleDescent(unittest.TestCase):
    def test_cross_module_transaction(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            graph = {"Core": [], "Host": ["Core"], "Middle": ["Host"], "Consumer": ["Middle"]}
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True)
            git("init", "-q", "-b", "main")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@localhost")
            (root / ".gitignore").write_text(".lake/\n")
            def expr(n):
                return f"({n} + 100) * ({n} + 200) + ({n} + 300) * ({n} + 400) + ({n} + 500) * ({n} + 600) + sharedBase {n}"
            sources = {
                "Core": "def sharedBase (n : Nat) : Nat := Nat.succ n\n",
                "Host": f"import Core\nnamespace Demo\n-- π: preserve\ndef alpha (n : Nat) : Nat := {expr('n')} + 17\nend Demo\n",
                "Middle": "import Host\ndef middle (n : Nat) : Nat := Demo.alpha n\n",
                "Consumer": f"import Middle\nnamespace Other\ndef beta (x : Nat) : Nat := {expr('x')} + 23\nend Other\n",
            }
            modules = {n: SimpleNamespace(name=n, owner="Fixture", path=root / (n + ".lean"),
                                          imports=deps, options=("-DwarningAsError=true",))
                       for n, deps in graph.items()}
            for n, source in sources.items():
                modules[n].path.write_text(source, encoding="utf-8")
            project = SimpleNamespace(qualification_modules=lambda: modules, graph=lambda _: graph,
                                      read_source=lambda p: p.read_text(encoding="utf-8"))
            git("add", ".")
            git("commit", "-qm", "baseline")
            revision = git("rev-parse", "HEAD").strip()
            order = topological_order(graph)
            discovery = root / ".lake/discovery"
            env = dict(os.environ, LEAN_PATH=str(discovery))
            for n in order:
                compile_variant(root, env, discovery, modules[n], sources[n].encode())
            report = discover(root, modules, propose=True, env=env)
            preview = helper_previews(root, project, report, 20, search_path=str(discovery))
            rows = [r for r in preview["rows"] if r["kind"] == "helper-bundle"
                    and set(r["members"]) == {"Demo.alpha", "Other.beta"}]
            self.assertEqual(len(rows), 1, preview)
            row = rows[0]
            self.assertEqual(row["status"], "module-checked", row)
            self.assertEqual(row["host"], "Host")
            self.assertEqual(row["comparison"]["retainedModules"], ["Consumer", "Host", "Middle"])
            self.assertEqual({e["module"] for e in row["edits"]}, {"Host", "Consumer"})
            self.assertLess(row["after"]["tokens"], row["before"]["tokens"])
            self.assertIn("π: preserve", next(e["replacement"] for e in row["edits"] if e["module"] == "Host"))
            self.assertEqual((root / "Host.lean").read_text(), sources["Host"])
            print("Bundle score:", row["before"]["tokens"], "->", row["after"]["tokens"], flush=True)
            prior = root / ".lake/evidence"
            prior.mkdir()
            def qualify(checkout, candidate, bank, evidence, output, *, gir, discovery=None, baseline=None):
                # Ordinary replay is represented by actual local fixture compilation.
                # The observation, native scorer and kernel comparison are production code.
                actual = {n: SimpleNamespace(**{**vars(m), "path": checkout / m.path.name})
                          for n, m in modules.items()}
                out = output.with_suffix(".compiled")
                qualified_env = dict(os.environ, LEAN_PATH=str(out))
                keys, hashes = {}, {}
                for n in order:
                    data = actual[n].path.read_bytes()
                    hashes[actual[n].path.name] = sha(data)
                    keys[n] = sha(json.dumps([hashes[actual[n].path.name], [keys[d] for d in graph[n]]]).encode())
                    compile_variant(checkout, qualified_env, out, actual[n], data)
                manifest = SimpleNamespace(files=hashes, source_key=sha(json.dumps(hashes, sort_keys=True).encode()))
                cache = SimpleNamespace(missing=order, valid=[])
                request = dict(kind="helper-bundle", host=row["host"], helper=row["helper"], members=row["members"],
                               sourceHashes={e["module"]: hashes[e["path"]] for e in candidate["edits"]},
                               baseline=str(baseline) if baseline else None)
                observation = replacement.observe(checkout, qualified_env, out, actual, graph, keys, manifest,
                                                  {}, cache, request, output)
                output.write_text(json.dumps(observation))
                return observation
            def run(candidate, branch):
                return tx.qualify_best(root, {"rows": [candidate], "limit": 0, "helperLimit": 20},
                                       evidence_from=prior, adopt_branch=branch)
            with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}):
                stale = copy.deepcopy(row)
                stale["edits"][-1]["sourceSha256"] = "wrong"
                with patch.object(tx, "_qualify") as replay:
                    with self.assertRaisesRegex(ValueError, "changed since preview"):
                        run(stale, "descent/stale")
                    replay.assert_not_called()
                with patch.object(tx, "_qualify", side_effect=qualify):
                    result = run(row, "descent/bundle")
                self.assertTrue(result["adopted"])
                self.assertEqual(result["after"]["comparison"]["retainedModules"], ["Consumer", "Host", "Middle"])
                self.assertEqual(result["after"]["sourceScore"], row["after"])
                self.assertEqual(git("diff", "--name-only", revision, "descent/bundle").splitlines(),
                                 ["Consumer.lean", "Host.lean"])
                self.assertEqual(git("rev-parse", "HEAD").strip(), revision)
                # Corrupt a retained intermediate object after baseline qualification.
                def corrupted(*args, **kwargs):
                    baseline = kwargs.get("baseline")
                    if baseline:
                        (baseline.with_suffix(".objects") / "Middle.olean").unlink()
                    return qualify(*args, **kwargs)
                with patch.object(tx, "_qualify", side_effect=corrupted):
                    with self.assertRaisesRegex(ValueError, "missing qualified module object"):
                        run(row, "descent/rejected")
                self.assertEqual(git("branch", "--list", "descent/rejected"), "")
                self.assertEqual(git("worktree", "list", "--porcelain").count("worktree "), 1)
                self.assertEqual(git("status", "--porcelain"), "")


if __name__ == "__main__":
    unittest.main()
