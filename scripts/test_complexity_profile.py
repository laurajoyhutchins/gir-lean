"""Unit tests for the complexity policy (no Lean build required)."""
import unittest
from unittest.mock import patch
from girtools import complexity as c


def review(**axes):
    return {"schema": 1, "base_revision": "base",
            "candidate_revision": "candidate", "comparison_scope": "test",
            "axes": axes}


def relation(value):
    return {"relation": value, "kind": "reviewed", "evidence": "test fixture"}


class ComplexityPolicyTests(unittest.TestCase):
    def test_higher_priority_improvement_dominates(self):
        r = c.compare(review(algorithm_time=relation("better"),
                             proof_time=relation("worse")))
        self.assertEqual((r["decision"], r["decisive_axis"]),
                         ("improvement", "algorithm_time"))
        self.assertFalse(r["evidence_verified"])

    def test_regression_dominates(self):
        r = c.compare(review(algorithm_time=relation("worse"),
                             algorithm_space=relation("better")))
        self.assertEqual(r["decision"], "regression")

    def test_unknown_blocks_lower_axis(self):
        r = c.compare(review(proof_time=relation("better")))
        self.assertEqual((r["decision"], r["decisive_axis"]),
                         ("unresolved", "algorithm_time"))

    def test_second_axis_after_equality(self):
        r = c.compare(review(algorithm_time=relation("equal"),
                             algorithm_space=relation("better")))
        self.assertEqual(r["decisive_axis"], "algorithm_space")

    def test_all_equal(self):
        self.assertEqual(c.compare(review(**{a: relation("equal") for a in c.AXES}))
                         ["decision"], "equal")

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
        self.assertTrue(r["source_snapshot"]["anchors_match"])
        self.assertEqual(r["symbolic_bound"]["status"], "source_snapshot_only")
        self.assertTrue(all(a["measurement"] is None for a in r["axes"].values()))

    def test_changed_anchors_mark_stale(self):
        with patch.object(c, "git", return_value="changed"):
            bound = c.report("HEAD")["symbolic_bound"]
            self.assertEqual(bound["status"], "stale")
            for key in ("typed_time", "typed_state_size", "compiled_time",
                        "compiled_space", "phase_profile_declaration"):
                self.assertIsNone(bound[key])

    def test_space_is_not_independent(self):
        def fake_git(*args):
            target = args[-1]
            return c.BASELINE if target.endswith("^{commit}") else c.SOURCES[target.split(":", 1)[1]]
        with patch.object(c, "git", side_effect=fake_git):
            bound = c.report("HEAD")["symbolic_bound"]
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
        self.assertEqual(result["degree"], 3)
        self.assertEqual(result["revision"], "abc")
        self.assertEqual(result["typed_space"]["status"],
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
        env = {"LEAN_PATH": "/isolated"}
        with patch.object(c, "git", side_effect=["", "abc", "", "abc"]), \
             patch.object(c.subprocess, "run") as build, \
             patch.object(c.subprocess, "check_output",
                          return_value="GIR_PREPARED_RESOURCE 17 3 2") as query:
            result = c.replay_prepared(env, "abc", {c.PREPARED_MODULE: "key"}, 1, 5)
        self.assertEqual(result["verification"], {"module_key": "key", "fresh_modules": 1,
                                                  "reused_modules": 5})
        self.assertEqual(query.call_args.args[0][0], "lean")
        self.assertEqual(query.call_args.kwargs["env"], env)
        build.assert_not_called()

    def test_replay_query_rejects_missing_module(self):
        with patch.object(c, "query_prepared") as query:
            with self.assertRaises(ValueError):
                c.replay_prepared({}, "abc", {}, 0, 0)
            query.assert_not_called()


    def test_machine_profile_preserves_symbolic_parameters(self):
        r = c.machine_symbolic_report()
        self.assertIsNone(r["typed"]["parameters"]["K"]["value"])
        self.assertIn("concreteWordCounterWitness.coefficient", r["typed"]["parameters"]["K"]["lean_term"])
        self.assertIsNone(r["compiled_time"]["c"]["value"])
        self.assertIn("overheadPolynomial.degree", r["compiled_time"]["c"]["lean_term"])
        self.assertEqual(r["compiled_space"]["kind"], "time_derived_stack_cells")
        self.assertIsNone(r["compiled_space"]["independent_workspace"])

    def test_machine_profile_uses_replay_catalog(self):
        env = {"LEAN_PATH": "/isolated"}
        keys = {c.PREPARED_MODULE: "prepared-key", c.MACHINE_MODULE: "machine-key"}
        with patch.object(c, "git", side_effect=["", "abc"] * 3), \
             patch.object(c, "query_prepared", return_value={"coefficient": 17, "degree": 3, "cursor_layers": 2}), \
             patch.object(c, "query_machine_symbolic") as probe:
            r = c.replay_prepared(env, "abc", keys, 1, 5)
        probe.assert_called_once_with(env)
        self.assertEqual(r["machine"]["module_key"], "machine-key")
        self.assertEqual(r["typed_space"]["profile_path"], "machine.prepared_storage")
        self.assertEqual(r["compiled_space"]["status"], "time_derived_symbolic_certificate")

    def test_machine_probe_fail_closed(self):
        for output in ("", "GIR_MACHINE_SYMBOLIC_V2",
                       "GIR_MACHINE_SYMBOLIC_V1\nGIR_MACHINE_SYMBOLIC_V1"):
            with self.subTest(output=output), \
                 patch.object(c.subprocess, "check_output", return_value=output), \
                 self.assertRaises(ValueError):
                c.query_machine_symbolic({})

    def test_machine_probe_does_not_evaluate_large_polynomial_parameters(self):
        with patch.object(c.subprocess, "check_output",
                          return_value="GIR_MACHINE_SYMBOLIC_V1") as query:
            c.query_machine_symbolic({"LEAN_PATH": "/isolated"})
        self.assertEqual(query.call_args.args[0][0], "lean")
        self.assertNotIn("#eval concrete", c.MACHINE_PROBE)
        self.assertIn("executableMachine_uniform_time_envelope", c.MACHINE_PROBE)

if __name__ == "__main__":
    unittest.main()
