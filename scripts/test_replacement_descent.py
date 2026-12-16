"""Exercise mixed replacement transactions and qualified helper object retention."""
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


def score(n):
    return dict(tokens=n, parser_tokens=n, projection_dots=0, extra_path_units=0,
                internal_nodes=0, synthetic=0, missing=0, commands=1)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class MixedDescent(unittest.TestCase):
    def test_mixed_transaction(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], text=True)
            git("init", "-q", "-b", "main")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@localhost")
            (root / ".gitignore").write_text(".lake/\n")
            (root / "Canon.lean").write_text("def canonical (n : Nat) := n + 1 + 2 + 3\n")
            original = (b"import Canon\ndef a (n : Nat) := n + 1 + 2 + 3\n"
                        b"def b (n : Nat) := n + 1 + 2 + 4\ndef c (n : Nat) := n + 1 + 2 + 5\n")
            shared = (b"import Canon\ndef h (n k : Nat) := n + 1 + 2 + k\n"
                      b"def a (n : Nat) := n + 1 + 2 + 3\n"
                      b"def b (n : Nat) := h n 4\ndef c (n : Nat) := h n 5\n")
            final = shared.replace(b"n + 1 + 2 + 3", b"canonical n")
            (root / "Dup.lean").write_bytes(original)
            git("add", ".")
            git("commit", "-qm", "baseline")
            base = git("rev-parse", "HEAD").strip()
            prior = root / ".lake/evidence"
            prior.mkdir(parents=True)
            def edit(before, after, old, new, **identity):
                return dict(status="module-checked", path="Dup.lean", module="Dup", **identity,
                            sourceSha256=sha(before), candidateSha256=sha(after),
                            before=score(old), after=score(new), startByte=0,
                            endByte=len(before), replacement=after.decode())
            helper = edit(original, shared, 60, 45, kind="helper", helper="h", members=["b", "c"])
            alias = edit(original, original.replace(b"n + 1 + 2 + 3", b"canonical n"),
                         60, 54, kind="exact", target="a", representative="canonical")
            rediscovered = edit(shared, final, 45, 39, kind="exact", target="a", representative="canonical")
            calls = []
            def qualify(checkout, row, bank, evidence, output, *, gir, discovery=None, baseline=None):
                source = (checkout / "Dup.lean").read_bytes()
                checksum = sha(source)
                candidate = checksum == row["candidateSha256"]
                self.assertIn(checksum, (row["sourceSha256"], row["candidateSha256"]))
                self.assertTrue(gir)
                self.assertEqual(evidence, prior)
                calls.append((bank, row["kind"], candidate))
                observation = dict(kind=row["kind"], targetModule="Dup", sourceSha256=checksum,
                                   moduleKey=checksum, sourceKey=checksum, externalEnvironment="env",
                                   dependencyKeys={"Canon": "canon"}, acceptanceEvidence=False,
                                   sourceScore=row["after"] if candidate else row["before"])
                if row["kind"] == "helper":
                    observation.update(helper="h", members=["b", "c"])
                    if candidate:
                        self.assertEqual(baseline.name, "before-0.json")
                        observation.update(baselineModuleKey=sha(original), comparison={
                            "status": "kernel-checked", "module": "Dup", "helper": "h",
                            "members": ["b", "c"], "acceptanceEvidence": False})
                    else:
                        self.assertIsNone(baseline)
                        observation["baselineObjects"] = {"Dup.olean": "digest"}
                else:
                    observation.update(target="a", representative="canonical", representativeModule="Canon",
                                       representativeKey="canon", axioms=[])
                if discovery:
                    request, destination = discovery
                    self.assertEqual(json.loads(request.read_text()),
                                     {"modules": ["Canon", "Dup"], "limit": 2, "helperLimit": 2})
                    self.assertEqual(source, shared)
                    destination.write_text(json.dumps(dict(kind="advisory-source-descent", acceptanceEvidence=False,
                                                           modules=["Canon", "Dup"], limit=2, helperLimit=2,
                                                           sourceKey=checksum, rows=[rediscovered])))
                return observation
            def run(branch):
                return tx.qualify_best(root, {"rows": [alias, helper], "limit": 2, "helperLimit": 2},
                                       evidence_from=prior, gir=True, scope=["Canon", "Dup"],
                                       steps=2, adopt_branch=branch)
            with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}):
                with patch.object(tx, "_qualify", side_effect=qualify):
                    result = run("descent/mixed")
                self.assertEqual([i["candidate"]["kind"] for i in result["iterations"]], ["helper", "exact"])
                self.assertEqual(len({c[0] for c in calls}), 1)
                self.assertEqual(git("show", "descent/mixed:Dup.lean").encode(), final)
                self.assertEqual(git("rev-parse", "HEAD").strip(), base)
                self.assertEqual((root / "Dup.lean").read_bytes(), original)
                def missing_proof(*args, **kwargs):
                    row = qualify(*args, **kwargs)
                    row.pop("comparison", None)
                    return row
                with patch.object(tx, "_qualify", side_effect=missing_proof):
                    with self.assertRaisesRegex(ValueError, "helper round-trip"):
                        run("descent/rejected")
                self.assertEqual(git("branch", "--list", "descent/rejected"), "")
                self.assertEqual(git("worktree", "list", "--porcelain").count("worktree "), 1)


class QualifiedObjects(unittest.TestCase):
    def test_helper_snapshot(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory).resolve()
            root = scratch / "checkout"
            root.mkdir()
            source = root / "Fixture.lean"
            original = b"def a (n : Nat) : Nat := n + 17\ndef b (x : Nat) : Nat := x + 23\n"
            edited = b"def h (n k : Nat) : Nat := n + k\ndef a (n : Nat) : Nat := h n 17\ndef b (x : Nat) : Nat := h x 23\n"
            env = dict(os.environ)
            modules = {"Fixture": SimpleNamespace(path=source)}
            cache = SimpleNamespace(missing=["Fixture"], valid=[])
            graph = {"Fixture": []}
            base_path = scratch / "before.json"
            after_path = scratch / "after.json"
            request = dict(kind="helper", module="Fixture", helper="h", members=["a", "b"], baseline=None)
            def compile_and_observe(data, phase, output, baseline):
                source.write_bytes(data)
                out = scratch / phase
                out.mkdir(exist_ok=True)
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", str(out / "Fixture.olean"),
                                str(source)], cwd=root, env=env, check=True, capture_output=True, text=True)
                imported = dict(env, LEAN_PATH=str(out))
                checksum = sha(data)
                manifest = SimpleNamespace(files={"Fixture.lean": checksum}, source_key=checksum)
                with patch("lean_verification.descent.score_source", return_value=score(20 if baseline is None else 10)):
                    return replacement.observe(root, imported, out, modules, graph, {"Fixture": checksum},
                                               manifest, {}, cache,
                                               {**request, "sourceSha256": checksum, "baseline": baseline}, output)
            before = compile_and_observe(original, "base", base_path, None)
            base_path.write_text(json.dumps(before))
            self.assertIn("Fixture.olean", before["baselineObjects"])
            # The original replay tree can disappear before the next replay.
            (scratch / "base/Fixture.olean").unlink()
            after = compile_and_observe(edited, "candidate", after_path, str(base_path))
            self.assertEqual(after["comparison"]["status"], "kernel-checked")
            self.assertEqual(after["baselineModuleKey"], before["moduleKey"])
            bad = edited.replace(b"h x 23", b"h x 24")
            with self.assertRaisesRegex(ValueError, "not definitionally equal"):
                compile_and_observe(bad, "bad", scratch / "bad.json", str(base_path))
            (base_path.with_suffix(".objects") / "Fixture.olean").write_bytes(b"corrupted")
            with self.assertRaisesRegex(ValueError, "baseline objects changed"):
                compile_and_observe(edited, "corrupt", scratch / "corrupt.json", str(base_path))

    def test_demand_rewrite_snapshot(self):
        from lean_verification.demand_descent import demand_previews
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory).resolve()
            root = scratch / "checkout"
            root.mkdir()
            source = root / "Fixture.lean"
            original = b"def demandMeasure : Nat := (List.replicate 5 17).length\ndef untouched : Nat := 42\n"
            source.write_bytes(original)
            module = SimpleNamespace(name="Fixture", path=source, options=("-DwarningAsError=true",))
            modules = {"Fixture": module}
            project = SimpleNamespace(qualification_modules=lambda: modules,
                                      read_source=lambda path: path.read_text())
            report = dict(kind="demand-report", advisory=True, targets=["Fixture"],
                          candidateDeclarations=1, candidates=[dict(module="Fixture", name="demandMeasure",
                              observationProposal=dict(status="kernel-checked", value="5"))])
            row = demand_previews(root, project, report, 1, search_path="")["rows"][0]
            self.assertEqual(row["status"], "module-checked", row)
            self.assertLess(row["after"]["tokens"], row["before"]["tokens"])
            edited = original[:row["startByte"]] + row["replacement"].encode() + original[row["endByte"]:]
            self.assertEqual(sha(edited), row["candidateSha256"])
            self.assertEqual(source.read_bytes(), original)
            env = dict(os.environ)
            cache = SimpleNamespace(missing=["Fixture"], valid=[])
            request = dict(kind="rewrite", module="Fixture", target="demandMeasure", baseline=None)
            base_path = scratch / "before.json"

            def compile_and_observe(data, phase, baseline):
                source.write_bytes(data)
                out = scratch / phase
                out.mkdir()
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", str(out / "Fixture.olean"),
                                str(source)], cwd=root, env=env, check=True, capture_output=True, text=True)
                checksum = sha(data)
                manifest = SimpleNamespace(files={"Fixture.lean": checksum}, source_key=checksum)
                with patch("lean_verification.descent.score_source", return_value=row["before"] if baseline is None else row["after"]):
                    return replacement.observe(root, dict(env, LEAN_PATH=str(out)), out, modules,
                                               {"Fixture": []}, {"Fixture": checksum}, manifest, {}, cache,
                                               {**request, "sourceSha256": checksum, "baseline": baseline},
                                               scratch / (phase + ".json"))

            before = compile_and_observe(original, "before", None)
            base_path.write_text(json.dumps(before))
            after = compile_and_observe(edited, "after", str(base_path))
            tx._validate_pair(row, before, after)
            with self.assertRaisesRegex(ValueError, "missing qualified rewrite"):
                tx._validate_pair(row, before, {**after, "comparison": None})
            with self.assertRaisesRegex(ValueError, "not strictly improving"):
                tx._validate_pair(row, before, {**after, "sourceScore": before["sourceScore"]})
            with self.assertRaisesRegex(ValueError, "not definitionally equal"):
                compile_and_observe(edited.replace(b"(5)", b"(6)"), "bad", str(base_path))
            with self.assertRaisesRegex(ValueError, "unrelated declaration changed"):
                compile_and_observe(edited.replace(b"42", b"43"), "unrelated", str(base_path))

class RuntimeDescent(unittest.TestCase):
    def test_runtime_policy_requires_evidence_even_at_equal_score(self):
        from lean_verification.runtime_benchmark import METRIC, PAIRS, improves
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            original, edited = b"def f := 1 + 1\n", b"def f := 2 + 0\n"
            (root / "Example.lean").write_bytes(original)
            workload = b"import Example\ndef main : IO Unit := IO.println f\n"
            (root / "Bench.lean").write_bytes(workload)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            spec = dict(path="Bench.lean", sha256=sha(workload), module="Example")
            row = dict(kind="rewrite", module="Example", target="f", path="Example.lean",
                       sourceSha256=sha(original), candidateSha256=sha(edited),
                       startByte=0, endByte=len(original), replacement=edited.decode(),
                       before=score(10), after=score(10), status="scored-benchmark", benchmark=spec)
            self.assertEqual(tx._prepare_edits(root, row, ranked=True), {"Example.lean": edited})
            with self.assertRaisesRegex(ValueError, "strictly improve"):
                tx._prepare_edits(root, {k: v for k, v in row.items() if k != "benchmark"}
                                  | {"status": "scored-improving"}, ranked=True)
            common = dict(kind="rewrite", targetModule="Example", target="f", benchmark=spec,
                          externalEnvironment="env", dependencyKeys={}, acceptanceEvidence=False,
                          sourceScore=score(10))
            before = dict(common, sourceSha256=sha(original), moduleKey="old",
                          baselineObjects={"Example.olean": "digest"})
            comparison = dict(metric=METRIC, benchmark=spec, baselineModuleKey="old",
                              candidateModuleKey="new", beforeNs=[1_000_000_000]*PAIRS,
                              afterNs=[800_000_000]*PAIRS, outputSha256="a"*64)
            after = dict(common, sourceSha256=sha(edited), moduleKey="new", baselineModuleKey="old",
                         comparison=dict(status="kernel-checked", module="Example", target="f",
                                         acceptanceEvidence=False), runtimeComparison=comparison)
            self.assertTrue(improves(comparison, spec, "old", "new"))
            tx._validate_pair(row, before, after)
            with self.assertRaisesRegex(ValueError, "missing qualified rewrite"):
                tx._validate_pair(row, before, {**after, "comparison": None})
            with self.assertRaisesRegex(ValueError, "runtime comparison"):
                tx._validate_pair(row, before, {**after, "runtimeComparison": None})
            with self.assertRaisesRegex(ValueError, "runtime workload"):
                tx._validate_pair(row, before, {**after, "runtimeComparison": {**comparison,
                    "afterNs": [800_000_000]*(PAIRS-1) + [1_050_000_000]}})
            with self.assertRaisesRegex(ValueError, "benchmark identity"):
                tx._validate_pair(row, before, {**after, "benchmark": {**spec, "sha256": "b"*64}})
            with self.assertRaisesRegex(ValueError, "runtime comparison"):
                tx._validate_pair(row, before, {**after, "runtimeComparison": {**comparison,
                    "baselineModuleKey": "stale"}})
            with self.assertRaisesRegex(ValueError, "invalid paired runtime samples"):
                improves({**comparison, "afterNs": [1]}, spec, "old", "new")
            request = dict(kind="rewrite", module="Example", target="f", baseline=None,
                           sourceSha256=sha(original), benchmark=spec)
            self.assertEqual(replacement.request_identity(request), {"target": "f"})
            with self.assertRaisesRegex(ValueError, "rewritten module"):
                replacement.request_identity({**request, "benchmark": {**spec, "module": "Other"}})

    def test_runtime_benchmark_uses_fixed_source_and_both_objects(self):
        from lean_verification.runtime_benchmark import compare, make_spec, PAIRS, METRIC
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            source = root / "Bench.lean"
            source.write_text("import Fixture\ndef main : IO Unit := IO.println result\n")
            digest = sha(source.read_bytes())
            manifest = SimpleNamespace(tracked={"Bench.lean"}, files={"Bench.lean": digest})
            spec = make_spec(root, manifest, Path("Bench.lean"))
            self.assertEqual(spec, dict(path="Bench.lean", sha256=digest, module="Fixture"))
            def build(name, definition):
                out = root / name
                out.mkdir()
                path = out / "Fixture.lean"
                path.write_text(definition)
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", "Fixture.olean", "Fixture.lean"],
                               cwd=out, check=True, capture_output=True, text=True)
                return out
            before = build("before", "def result : Nat := 1 + 1\n")
            after = build("after", "def result : Nat := 2\n")
            bad = build("bad", "def result : Nat := 3\n")
            env = dict(os.environ, LEAN_PATH=str(after))
            with patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}):
                report = compare(root, manifest, spec, env, before, after, "old", "new")
                self.assertEqual(report["metric"], METRIC)
                self.assertEqual(report["outputSha256"], sha(b"2\n"))
                self.assertEqual(len(report["beforeNs"]), PAIRS)
                self.assertEqual(len(report["afterNs"]), PAIRS)
                # Timing is deliberately not asserted on shared runners.
                with self.assertRaisesRegex(ValueError, "output differs"):
                    compare(root, manifest, spec, env, before, bad, "old", "bad")
                source.write_text(source.read_text() + "\n")
                with self.assertRaisesRegex(ValueError, "source changed"):
                    compare(root, manifest, spec, env, before, after, "old", "new")


if __name__ == "__main__":
    unittest.main()
