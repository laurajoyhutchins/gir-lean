"""Regression of module-ordered scoring, reply binding and cleanup."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_verification.scoring_session import evaluate_jobs, score_reply


class Worker:
    def __init__(self):
        self.calls = []
        self.starts = []
        self.module = None
        self.closed = False

    def request(self, module, name, path):
        assert Path(path).read_text() == name
        if self.module != module:
            self.starts.append(module)
        self.module = module
        self.calls.append((module, name))
        if name == "timeout":
            self.module = None
            raise subprocess.TimeoutExpired([name], 1)
        return {"module": module, "name": name}

    def close(self):
        self.closed = True
        self.module = None


class GroupedPreview(unittest.TestCase):
    def test_mixed_requests_and_report_order(self):
        worker = Worker()
        resumed, scratch_paths = [], []

        def job(name, parts):
            with tempfile.TemporaryDirectory() as tmp:
                scratch_paths.append(Path(tmp))
                requests = []
                for i, (module, value) in enumerate(parts):
                    path = Path(tmp) / str(i)
                    path.write_text(value)
                    requests.append((module, (value, str(path))))
                replies = yield requests
                self.assertTrue(worker.closed)
                self.assertTrue(Path(tmp).is_dir())
                resumed.append(name)
                return name, [score_reply(reply) for reply in replies]

        plans = [("alias-a", [("A", "exact-a")]),
                 ("alias-b", [("B", "exact-b")]),
                 ("helper-a", [("A", "helper-a")]),
                 ("helper-b", [("B", "helper-b")]),
                 ("bundle-1", [("A", "host-1"), ("C", "member-1")]),
                 ("bundle-2", [("B", "host-2"), ("C", "member-2")])]
        old = [module for _, parts in plans for module, _ in parts]
        old_starts = sum(i == 0 or module != old[i-1] for i, module in enumerate(old))
        rows = evaluate_jobs(".", "", [job(*plan) for plan in plans], session=worker)
        self.assertEqual(old_starts, 8)
        self.assertEqual(worker.starts, ["A", "B", "C"])
        self.assertEqual(worker.calls, sorted([part for _, parts in plans for part in parts], key=lambda p: p[0]))
        self.assertEqual(resumed, [name for name, _ in plans])
        self.assertEqual(rows, [(name, [{"module": m, "name": v} for m, v in parts]) for name, parts in plans])
        self.assertTrue(all(not p.exists() for p in scratch_paths))

    def test_failure_isolated_and_early_return(self):
        worker = Worker()
        with tempfile.TemporaryDirectory() as tmp:
            def job(module, name):
                path = Path(tmp) / name
                path.write_text(name)
                replies = yield [(module, (name, str(path)))]
                try:
                    return score_reply(replies[0])
                except subprocess.TimeoutExpired:
                    return {"status": "not-verified"}

            def early():
                if False:
                    yield []
                return {"status": "unsupported"}

            rows = evaluate_jobs(".", "", [job("A", "timeout"), early(), job("A", "valid")], session=worker)
            self.assertEqual(rows, [{"status": "not-verified"}, {"status": "unsupported"},
                                    {"module": "A", "name": "valid"}])
            self.assertEqual(worker.starts, ["A", "A"])
            self.assertTrue(worker.closed)

    def test_abort_closes_every_job(self):
        worker = Worker()
        paths = []

        def job():
            with tempfile.TemporaryDirectory() as tmp:
                paths.append(Path(tmp))
                yield []
                raise RuntimeError("unexpected candidate failure")

        with self.assertRaisesRegex(RuntimeError, "unexpected candidate failure"):
            evaluate_jobs(".", "", [job(), job()], session=worker)
        self.assertTrue(worker.closed)
        self.assertTrue(all(not p.exists() for p in paths))


    def test_combined_driver_preserves_budgets_and_bundle_score(self):
        import json
        from types import SimpleNamespace
        from unittest.mock import patch
        from lean_verification import descent, helper_descent

        def score(n):
            return dict(tokens=n, parser_tokens=n, projection_dots=0, extra_path_units=0,
                        internal_nodes=0, synthetic=0, missing=0, commands=1)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            graph = {"Core": [], "A": ["Core"], "B": ["A"], "C": ["A"]}
            modules = {n: SimpleNamespace(name=n, path=root / (n + ".lean"),
                                          imports=deps, owner="Fixture", options=())
                       for n, deps in graph.items()}
            for n, module in modules.items():
                module.path.write_text(f"def {n.lower()} : Nat := 1\n")
            project = SimpleNamespace(qualification_modules=lambda: modules, graph=lambda _: graph,
                                      read_source=lambda p: p.read_text())
            groups = []
            for n in ("C", "B", "A"):
                groups.append({"members": [{"name": "canonical", "module": "Core"},
                                           {"name": n.lower(), "module": n}],
                               "proposal": {"kind": "exact-reuse", "replacements": [
                                   {"status": "kernel-checked", "target": n.lower(),
                                    "replacement": "canonical"}]}})

            def helper_group(helper, owners):
                plan = {"helper": helper, "type": "Nat", "value": "1",
                        "members": [{"name": name, "parameters": [], "body": helper}
                                    for name in owners],
                        "requirements": [{"name": "canonical", "module": "Core"}]}
                return {"members": [{"name": name, "module": module}
                                    for name, module in owners.items()],
                        "proposal": {"status": "kernel-checked", "helper": helper, "sourcePlan": plan}}

            for n in ("C", "B", "A"):
                groups.append(helper_group(n.lower() + "Shared", {n.lower() + "1": n, n.lower() + "2": n}))
            groups.append(helper_group("crossShared", {"crossA": "A", "crossC": "C"}))
            report = {"propose": True, "groups": groups, "modules": sorted(graph), "placementImports": graph}
            calls, compiled = [], []
            worker = Worker()

            def request(module, mode, path, *args):
                self.assertFalse(worker.closed)
                source = Path(path).read_text()
                self.assertIn(f"def {module.lower()}", source)
                if worker.module != module:
                    worker.starts.append(module)
                worker.module = module
                calls.append((module, mode))
                n = {"A": 40, "B": 30, "C": 20}[module]
                base = dict(parseOnly=True, acceptanceEvidence=False, heartbeats="unmeasured",
                            before=score(n))
                if mode == "--exact-preview":
                    new = n-1 if module == "A" else n
                    return {**base, "target": args[0], "representative": args[1],
                            "status": "improving" if new < n else "not-improving", "after": score(new),
                            "startByte": 0, "endByte": 3, "replacement": "def"}
                plan = json.loads(Path(args[0]).read_text())
                if mode == "--helper-preview":
                    new = n-2 if module == "B" else n
                else:
                    self.assertEqual(mode, "--helper-part-preview")
                    self.assertEqual(args[1], "host" if module == "A" else "member")
                    new = n+3 if module == "A" else n-5
                return {**base, "helper": plan["helper"], "members": [m["name"] for m in plan["members"]],
                        "status": "improving" if new < n else "not-improving", "after": score(new),
                        "source": source + "-- preview\n"}

            worker.request = request

            def compile_fixture(kind, root, env, scratch, module, source):
                self.assertTrue(worker.closed)
                compiled.append((kind, module.name))
                obj = scratch / (module.name + ".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                obj.write_bytes(source)

            def compile_alias(*args):
                compile_fixture("exact", *args)

            def compile_helper(*args):
                compile_fixture("helper", *args)

            with patch("lean_verification.scoring_session.ScoringSession", return_value=worker), \
                    patch.object(descent, "compile_variant", side_effect=compile_alias), \
                    patch.object(descent, "check_alias", return_value={"axioms": []}), \
                    patch.object(helper_descent, "compile_variant", side_effect=compile_helper), \
                    patch.object(helper_descent, "compare_helper", return_value={"status": "kernel-checked"}), \
                    patch.object(helper_descent, "compare_bundle", return_value={"status": "kernel-checked"}):
                result = descent.combined_previews(root, project, report, 2, helper_limit=2, search_path=str(root))
            self.assertEqual(result["eligible"], 7)
            self.assertEqual(worker.starts, ["A", "B", "C"])
            self.assertEqual(calls, [("A", "--exact-preview"), ("A", "--helper-preview"),
                                     ("A", "--helper-part-preview"), ("B", "--exact-preview"),
                                     ("B", "--helper-preview"), ("C", "--helper-part-preview")])
            rows = result["rows"]
            self.assertEqual([(r["kind"], r["status"]) for r in rows],
                             [("exact", "module-checked"), ("exact", "not-improving"),
                              ("helper", "not-improving"), ("helper", "module-checked"),
                              ("helper-bundle", "module-checked")])
            self.assertEqual((rows[-1]["before"]["tokens"], rows[-1]["after"]["tokens"]), (60, 58))
            self.assertEqual(compiled, [("exact", "A"), ("exact", "A"), ("helper", "B"), ("helper", "B"),
                                        ("helper", "C"), ("helper", "A"), ("helper", "C")])
            self.assertTrue(all(m.path.read_text() == f"def {n.lower()} : Nat := 1\n" for n, m in modules.items()))

            # Qualification mode ranks hash-bound source edits without any
            # isolated baseline or candidate compilation.
            calls.clear()
            worker.closed = False
            worker.starts.clear()
            with patch("lean_verification.scoring_session.ScoringSession", return_value=worker), \
                    patch.object(descent, "compile_variant", side_effect=AssertionError("eager alias compilation")), \
                    patch.object(helper_descent, "compile_variant", side_effect=AssertionError("eager helper compilation")), \
                    patch.object(descent, "check_alias", side_effect=AssertionError("eager alias proof")), \
                    patch.object(helper_descent, "compare_helper", side_effect=AssertionError("eager helper proof")), \
                    patch.object(helper_descent, "compare_bundle", side_effect=AssertionError("eager bundle proof")):
                deferred = descent.combined_previews(root, project, report, 2, helper_limit=2,
                                                    search_path=str(root), score_only=True)
            self.assertTrue(deferred["scoreOnly"])
            self.assertEqual(deferred["eligible"], result["eligible"])
            self.assertEqual(worker.starts, ["A", "B", "C"])
            self.assertEqual([(r["kind"], r["status"]) for r in deferred["rows"]],
                             [("exact", "scored-improving"), ("exact", "not-improving"),
                              ("helper", "not-improving"), ("helper", "scored-improving"),
                              ("helper-bundle", "scored-improving")])
            for eager, scored in zip(rows, deferred["rows"]):
                self.assertEqual((eager["before"], eager["after"]), (scored["before"], scored["after"]))
                self.assertFalse(scored["acceptanceEvidence"])
                if scored["status"] == "scored-improving":
                    self.assertEqual(scored["affectedQualification"], "required")
                    self.assertNotIn("comparison", scored)
                    self.assertNotIn("beforeAxioms", scored)
                    if scored["kind"] == "helper-bundle":
                        self.assertEqual(scored["edits"], eager["edits"])
                    else:
                        self.assertEqual(scored["candidateSha256"], eager["candidateSha256"])


if __name__ == "__main__":
    unittest.main()
