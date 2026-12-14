"""Unit tests for the complexity policy (no Lean build required)."""
import unittest
from unittest.mock import patch
from girtools import complexity as c


RATE_OUTPUT = ("GIR_PREPARED_RESOURCE 17 3 2\n"
               "GIR_RATE_DENSITY 262144\n"
               "GIR_RATE_COMPONENT 1000 3 11 200 300 400 500\n"
               "GIR_RATE_COMPONENT 1000000 4 22 400 500 600 700\n"
               "GIR_RATE_COMPONENT 1000000000 4 33 600 700 800 900\n")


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
        self.assertEqual(r["effective_rate"]["compiled_time"], "(H(n)+c*G(n))/n")
        self.assertIsNone(r["effective_rate"]["numeric_compiled_rate"])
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


    def test_effective_rate_samples(self):
        samples = c.parse_rate_components(RATE_OUTPUT)
        profile = c.effective_rate_profile(samples, c.parse_rate_density(RATE_OUTPUT), 3)
        self.assertEqual(samples[0]["sparsification_visit_rate"],
                         {"numerator": 11, "denominator": 1000})
        self.assertIsNone(profile["numeric_compiled_time_rate"])
        self.assertEqual(profile["density_constant"], 262144)
        self.assertEqual(profile["physical_dimension_rate"],
                         "(m*keyExponent(n)+4*structuralExponent(C,n))/n")
        self.assertIn("max(keyExponent(n),t*dimensionExponent(C,m,n))", profile["typed_time_rate"])
        self.assertIn("b*dimensionExponent(C,m,n)", profile["typed_state_size_rate"])
        self.assertEqual(profile["asymptotic_upper_rate"]["order"], "O(log(s)/s)")
        self.assertEqual(profile["asymptotic_upper_rate"]["selector"], "monotone binary search")
        self.assertEqual(profile["asymptotic_upper_rate"]["budget_formula"],
                         "4+8*universalK(4*s^5)*(log2(s^5)+1)")
        self.assertEqual(profile["asymptotic_upper_rate"]["retrieval_width"],
                         "k=q*m; m=min positive m with (q*(q+1)*(2*k+1))^2*q^m<=4*(q+2)^m; q=4*s^5")
        self.assertEqual(profile["asymptotic_upper_rate"]["input_size_order"],
                         "O((log log n)^(6/5) / (log n)^(1/10))")
        self.assertEqual(profile["asymptotic_upper_rate"]["dominant_upper_envelope_components"],
                         ["principal"])
        self.assertEqual(samples[0]["principal_rate"],
                         {"numerator": 400, "denominator": 1000})

    def test_density_fail_closed(self):
        for output in ("", "GIR_RATE_DENSITY 0", RATE_OUTPUT + RATE_OUTPUT):
            with self.subTest(output=output), self.assertRaises(ValueError):
                c.parse_rate_density(output)

    def test_exponent_order_composition(self):
        self.assertEqual(c.exponent_order(("max", "retrieval_keys", "sparsification"))[2],
                         {"sparsification"})
        self.assertEqual(c.exponent_order(("sum", "retrieval_keys", "dense_support"))[2],
                         {"retrieval_keys", "dense_support"})
        with self.assertRaises(ValueError):
            c.exponent_order(("fixed_scale", "principal", "sparsification"))

    def test_rate_samples_fail_closed(self):
        for output in ("", RATE_OUTPUT + RATE_OUTPUT,
                       RATE_OUTPUT.replace("1000 3", "1000 2"),
                       RATE_OUTPUT.replace("1000 3 11", "1000 3 -11")):
            with self.subTest(output=output), self.assertRaises(ValueError):
                c.parse_rate_components(output)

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
                          return_value=RATE_OUTPUT):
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
                          return_value=RATE_OUTPUT):
            with self.assertRaises(ValueError):
                c.derive_prepared()


    def test_replay_query_uses_isolated_lean_without_build(self):
        env = {"LEAN_PATH": "/isolated"}
        with patch.object(c, "git", side_effect=["", "abc", "", "abc"]), \
             patch.object(c.subprocess, "run") as build, \
             patch.object(c.subprocess, "check_output",
                          return_value=RATE_OUTPUT) as query:
            result = c.replay_prepared(env, "abc", {c.PREPARED_MODULE: "key", **{m: "rate-key" for m in c.RATE_MODULES}}, 1, 5)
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


if __name__ == "__main__":
    unittest.main()
