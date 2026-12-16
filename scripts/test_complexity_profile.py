"""Unit tests for the complexity policy (no Lean build required)."""
import unittest
from unittest.mock import patch
from girtools import complexity as c
from lean_verification.certificates import certificate, SCHEMA


def review(**axes):
    return certificate("resource-review",
                       {"base_revision": "base", "candidate_revision": "candidate",
                        "comparison_scope": "test"}, {"axes": axes})


def relation(value):
    return {"relation": value, "kind": "reviewed", "evidence": "test fixture"}


class ComplexityPolicyTests(unittest.TestCase):
    def test_higher_priority_improvement_dominates(self):
        r = c.compare(review(algorithm_time=relation("better"),
                             proof_time=relation("worse")))
        self.assertEqual((r["evidence"]["decision"], r["evidence"]["decisive_axis"]),
                         ("improvement", "algorithm_time"))
        self.assertFalse(r["evidence"]["evidence_verified"])

    def test_regression_dominates(self):
        r = c.compare(review(algorithm_time=relation("worse"),
                             algorithm_space=relation("better")))
        self.assertEqual(r["evidence"]["decision"], "regression")

    def test_unknown_blocks_lower_axis(self):
        r = c.compare(review(proof_time=relation("better")))
        self.assertEqual((r["evidence"]["decision"], r["evidence"]["decisive_axis"]),
                         ("unresolved", "algorithm_time"))

    def test_second_axis_after_equality(self):
        r = c.compare(review(algorithm_time=relation("equal"),
                             algorithm_space=relation("better")))
        self.assertEqual(r["evidence"]["decisive_axis"], "algorithm_space")

    def test_all_equal(self):
        self.assertEqual(c.compare(review(**{a: relation("equal") for a in c.AXES}))
                         ["evidence"]["decision"], "equal")

    def test_requires_evidence(self):
        with self.assertRaises(ValueError):
            c.compare(review(algorithm_time={"relation": "better"}))

    def test_report_anchors_and_unmeasured_axes(self):
        def fake_git(*args):
            target = args[-1]
            if target.endswith("^{commit}"):
                return c.BASELINE
            return c.SOURCES[target.split(":", 1)[1]]
        with patch.object(c, "git", side_effect=fake_git):
            r = c.report("HEAD")
        self.assertTrue(r["evidence"]["source_snapshot"]["anchors_match"])
        self.assertEqual(r["evidence"]["symbolic_bound"]["status"], "source_snapshot_only")
        self.assertTrue(all(a["measurement"] is None for a in r["evidence"]["axes"].values()))

    def test_changed_anchors_mark_stale(self):
        with patch.object(c, "git", return_value="changed"):
            bound = c.report("HEAD")["evidence"]["symbolic_bound"]
            self.assertEqual(bound["status"], "stale")
            for key in ("typed_time", "typed_state_size", "compiled_time",
                        "compiled_space", "phase_profile_declaration"):
                self.assertIsNone(bound[key])

    def test_space_is_not_independent(self):
        def fake_git(*args):
            target = args[-1]
            return c.BASELINE if target.endswith("^{commit}") else c.SOURCES[target.split(":", 1)[1]]
        with patch.object(c, "git", side_effect=fake_git):
            bound = c.report("HEAD")["evidence"]["symbolic_bound"]
        self.assertEqual(bound["space_kind"], "time_derived_stack_cells")
        self.assertIsNone(bound["independent_compiled_space"])
        self.assertIsNone(bound["constants"])


    def test_parse_dynamic_lean_values(self):
        self.assertEqual(c.parse_prepared_profile(
            "noise\nGIR_PREPARED_RESOURCE 17 3 2\n"),
            {"coefficient": 17, "degree": 3, "cursor_layers": 2})

    def test_parse_fail_closed(self):
        for value in ("", "GIR_PREPARED_RESOURCE -1 3 2",
                      "GIR_PREPARED_RESOURCE 1 2 3\nGIR_PREPARED_RESOURCE 1 2 3"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                c.parse_prepared_profile(value)

    def test_derive_current_revision(self):
        with patch.object(c, "git", side_effect=["", "abc", "", "abc"]), \
             patch.object(c.subprocess, "run") as build, \
             patch.object(c.subprocess, "check_output",
                          return_value="GIR_PREPARED_RESOURCE 17 3 2"):
            result = c.derive_prepared()
        self.assertEqual(result["evidence"]["degree"], 3)
        self.assertEqual(result["subject"]["revision"], "abc")
        self.assertEqual(result["evidence"]["typed_space"]["status"],
                         "existential_witness_not_extracted")
        build.assert_called_once()

    def test_derive_rejects_dirty_checkout(self):
        with patch.object(c, "git", return_value=" M file"), \
             patch.object(c.subprocess, "run") as build:
            with self.assertRaises(ValueError):
                c.derive_prepared()
            build.assert_not_called()

    def test_derive_rejects_changed_revision(self):
        with patch.object(c, "git", side_effect=["", "abc", "", "def"]), \
             patch.object(c.subprocess, "run"), \
             patch.object(c.subprocess, "check_output",
                          return_value="GIR_PREPARED_RESOURCE 17 3 2"):
            with self.assertRaises(ValueError):
                c.derive_prepared()


    def test_replay_query_uses_isolated_lean_without_build(self):
        from lean_verification import replay_cache
        env = {"LEAN_PATH": "/isolated"}
        with patch.object(c, "git", side_effect=["", "abc", "", "abc"]), \
             patch.object(c.subprocess, "run") as build, \
             patch.object(replay_cache, "run_command",
                          return_value="GIR_PREPARED_RESOURCE 17 3 2") as query:
            result = c.replay_prepared(env, "abc", {c.PREPARED_MODULE: "key"}, 1, 5)
        self.assertEqual(result["evidence"]["verification"], {"module_key": "key", "fresh_modules": 1,
                                                  "reused_modules": 5})
        self.assertEqual(c.replay_profile(result, "abc"), result["evidence"])
        with self.assertRaises(ValueError):
            c.replay_profile(result, "wrong-revision")
        self.assertEqual(query.call_args.args[0][0], "lean")
        self.assertEqual(query.call_args.kwargs["env"], env)
        build.assert_not_called()

    def test_prepared_probe_reuses_only_exact_checked_closure(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from types import SimpleNamespace
        from lean_verification.replay_cache import Obligations
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            obj = out / (c.PREPARED_MODULE.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True)
            obj.write_bytes(b"checked object")
            keys = {c.PREPARED_MODULE: "module-key"}
            graph = {c.PREPARED_MODULE: []}
            def run(revision, fresh=False):
                checks = Obligations(directory=root / "bank", fresh=fresh)
                checks.bind_objects(SimpleNamespace(bank=checks.bank, keys=keys), graph, out)
                with patch.object(c, "clean_revision", return_value=revision):
                    result = c.replay_prepared({}, revision, keys, 0, 1, checks)
                checks.publish()
                return result, checks.results["prepared-complexity"]
            with patch.object(c, "query_prepared", return_value={
                    "coefficient": 17, "degree": 3, "cursor_layers": 2}) as query:
                first, mode = run("first")
                self.assertEqual(mode, "fresh")
                second, mode = run("second")
                self.assertEqual(mode, "reused")
                self.assertEqual(second["subject"]["revision"], "second")
                self.assertEqual(second["evidence"]["degree"], first["evidence"]["degree"])
                self.assertEqual(query.call_count, 1)
                obj.write_bytes(b"changed checked object")
                self.assertEqual(run("third")[1], "fresh")
                self.assertEqual(run("third", fresh=True)[1], "fresh")
                self.assertEqual(query.call_count, 3)

    def test_replay_query_rejects_missing_module(self):
        with patch.object(c, "query_prepared") as query:
            with self.assertRaises(ValueError):
                c.replay_prepared({}, "abc", {}, 0, 0)
            query.assert_not_called()

    def test_reports_are_informational_and_old_reviews_rejected(self):
        from girtools.receipts import valid_receipt
        profile = c.prepared_report("rev", {"coefficient": 2, "degree": 3}, "local")
        self.assertEqual((profile["schema"], profile["kind"]), (SCHEMA, "resource-profile"))
        self.assertFalse(valid_receipt(profile))
        with self.assertRaises(ValueError):
            c.compare({"schema": 1, "axes": {}})

    def test_machine_probe_uses_existing_obligation_bank(self):
        from unittest.mock import Mock
        obligations = Mock()
        obligations.run.side_effect = lambda name, roots, probe: probe()
        from pathlib import Path
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp, patch.object(c, "ROOT", Path(tmp)), \
             patch.object(c, "query_machine_symbolic") as query:
            evidence = {}
            c.attach_machine_profile(evidence, {}, {c.MACHINE_MODULE: "key"}, obligations)
            self.assertEqual(evidence["machine"]["status"], "concrete_envelope_not_in_catalog")
            query.assert_not_called()
            source = Path(tmp) / (c.MACHINE_MODULE.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True)
            source.write_text("theorem concreteCompiledTimeExponent_sublinear : True := trivial\n")
            c.attach_machine_profile(evidence, {}, {c.MACHINE_MODULE: "key"}, obligations)
        query.assert_called_once()
        self.assertEqual(obligations.run.call_args.args[:2],
                         ("machine-complexity", [c.MACHINE_MODULE]))
        self.assertEqual(evidence["machine"]["module_key"], "key")
        self.assertTrue(evidence["machine"]["compiled_space"]["independent_workspace"])

    def test_machine_profile_preserves_symbolic_parameters(self):
        r = c.machine_symbolic_report()
        self.assertIsNone(r["typed"]["parameters"]["K"]["value"])
        self.assertIn("concreteWordCounterWitness.coefficient",
                      r["typed"]["parameters"]["K"]["lean_term"])
        self.assertIsNone(r["compiled_time"]["c"]["value"])
        self.assertIn("overheadPolynomial.degree", r["compiled_time"]["c"]["lean_term"])
        self.assertEqual(r["compiled_space"]["kind"], "independent_workspace_stack_cells")
        self.assertTrue(r["compiled_space"]["independent_workspace"])
        self.assertNotIn("H(n)", r["compiled_space"]["form"])
        self.assertNotIn("T_compiled", r["compiled_space"]["form"])
        self.assertIn("concreteCompiledSpaceExponent",
                      r["compiled_space"]["normalized_exponent"]["lean_term"])

    def test_machine_probe_fail_closed(self):
        for output in ("", "GIR_MACHINE_SYMBOLIC_V2",
                       "GIR_MACHINE_SYMBOLIC\nGIR_MACHINE_SYMBOLIC"):
            with self.subTest(output=output), \
                 patch.object(c.subprocess, "check_output", return_value=output), \
                 self.assertRaises(ValueError):
                c.query_machine_symbolic({})

    def test_machine_probe_does_not_evaluate_large_polynomial_parameters(self):
        with patch.object(c.subprocess, "check_output",
                          return_value="GIR_MACHINE_SYMBOLIC") as query:
            c.query_machine_symbolic({"LEAN_PATH": "/isolated"})
        self.assertEqual(query.call_args.args[0][0], "lean")
        self.assertNotIn("#eval concrete", c.MACHINE_PROBE)
        self.assertIn("executableMachine_uniform_time_envelope", c.MACHINE_PROBE)
        self.assertIn("executableMachine_concrete_resources", c.MACHINE_PROBE)
        self.assertIn("concreteCompiledSpaceExponent_sublinear", c.MACHINE_PROBE)


if __name__ == "__main__":
    unittest.main()
