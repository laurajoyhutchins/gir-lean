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


if __name__ == "__main__":
    unittest.main()
