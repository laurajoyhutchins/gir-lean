import unittest
from collections import Counter
from check_lean_quality import added_line_errors, load_baseline, warnings


class QualityTests(unittest.TestCase):
    def test_warning_identity(self):
        sample = (
            "warning: GIR/A.lean:1:2: This simp argument is unused:\n  h\n"
            "warning: GIR/A.lean:1:2: This simp argument is unused:\n  h\n"
            "warning: GIR/A.lean:8:2: This simp argument is unused:\n  h\n"
            "warning: GIR/A.lean:9:2: This simp argument is unused:\n  g\n"
            "warning: vendor/A.lean:1:2: deprecated\n"
            "warning: research/contract/A.lean:1:2: deprecated\n"
        )
        self.assertEqual(warnings(sample), Counter({
            "GIR/A.lean | This simp argument is unused: h": 2,
            "GIR/A.lean | This simp argument is unused: g": 1,
            "research/contract/A.lean | deprecated": 1,
        }))

    def test_line_drift(self):
        self.assertEqual(warnings("warning: GIR/A.lean:1:2: bad"),
                         warnings("warning: GIR/A.lean:99:8: bad"))

    def test_source(self):
        diff = ("+++ b/GIR/A.lean\n+set_option linter.all false\n"
                "+set_option maxHeartbeats 0 in\n+set_option maxRecDepth 4096\n"
                "+set_option maxHeartbeats 500000 in\n"
                "+def x := 1  \n+++ b/vendor/A.lean\n+set_option linter.all false\n")
        self.assertEqual(len(added_line_errors(diff)), 4)

    def test_baseline(self):
        with self.assertRaises(ValueError):
            load_baseline('{"warnings":{"bad":0}}')
        self.assertFalse(Counter({"a": 1}) - Counter({"a": 2}))
        self.assertEqual(Counter({"a": 3}) - Counter({"a": 2}), Counter({"a": 1}))


if __name__ == "__main__":
    unittest.main()
